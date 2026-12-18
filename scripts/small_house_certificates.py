"""Reproduce the two small-house certificates. Lean checks the data independently.

Run python scripts/small_house_certificates.py from the repository root.
Pass --print to emit the matrix and projection literals in Lean syntax.
"""

import math
import sys
from fractions import Fraction
from pathlib import Path

LATTICE = Path(__file__).resolve().parents[1] / "CatLib/NumberTheory/SmallHouse/Lattice"
RADIX = 2**36
RESIDUES = [
    15 * i + 35 * j + 21 * k
    for i in range(1, 4)
    for j in range(1, 3)
    for k in range(1, 5)
]
POWERS = [(1, 13, 59, 73, 23, 89, 17, 43, 61), (1, 31, 67, 13, 29, 43, 17, 11, 37)]


def trace(k):
    return math.prod(p - 1 if k % p == 0 else -1 for p in (3, 5, 7))


def decompose(sign):
    """Complete one square at a time over the rationals."""
    matrix = [
        [Fraction(sign * trace(a + b) + trace(a - b)) for a in RESIDUES]
        for b in RESIDUES
    ]
    rows = []
    for i in range(24):
        pivot = matrix[i][i]
        v = [x / pivot for x in matrix[i]]
        den = math.lcm(*(x.denominator for x in v))
        rows.append(([int(x * den) for x in v], pivot / den**2))
        matrix = [
            [matrix[j][k] - pivot * v[j] * v[k] for k in range(24)]
            for j in range(24)
        ]
    scale = math.lcm(*(t.denominator for _, t in rows))
    return scale, [(v, int(t * scale)) for v, t in rows]


def cosine(k):
    """Round twice the cosine of k times pi / 210 to seven decimal places."""
    k = min(k % 420, -k % 420)
    unit = 10**26
    z = 2 * unit - (314159265358979323846 * k) ** 2 * unit // (210 * 2**20 * 10**20) ** 2
    for _ in range(20):
        z = z * z // unit - 2 * unit
    return round(Fraction(z, 10**19))


def line(v):
    pos = sum(max(0, x) * RADIX ** (23 - i) for i, x in enumerate(v))
    neg = sum(max(0, -x) * RADIX ** (23 - i) for i, x in enumerate(v))
    bias = -2 * sum(v)
    return f"⟨{pos},{neg},{max(bias, 0)},{max(-bias, 0)}⟩"


def enumerate_vectors(scale, rows):
    x = [0] * 24

    def visit(i, bound):
        if i < 0:
            yield tuple(x)
            return
        v, factor = rows[i]
        b = sum(v[j] * x[j] for j in range(i + 1, 24))
        for z in range(-2, 3):
            rest = bound - factor * (b + v[i] * z) ** 2
            if rest > 0:
                x[i] = z
                yield from visit(i - 1, rest)

    yield from visit(23, scale * 92)


def reproduce(s):
    scale, rows = decompose((-1) ** s)
    data = ",\n".join(
        f"  ⟨{line(v)},{t},{RADIX**i}⟩" for i, (v, t) in reversed(list(enumerate(rows)))
    )
    matrix = f"def scale{s} : ℕ := {scale}\ndef rows{s} : List Row := [\n{data}]"
    projections = {
        k: [cosine(k * (4 * e + 105 * s)) for e in RESIDUES] for k in POWERS[s]
    }
    first = f"def first{s} : Line :=\n  {line(projections[1])}"
    tests = ",\n".join(f"  ({k},{line(projections[k])})" for k in POWERS[s][1:])
    lines = f"{first}\n\ndef tests{s} : List (ℕ × Line) := [\n{tests}]"
    if "--print" in sys.argv:
        print(matrix, lines, sep="\n\n")
    else:
        for name, block in [("Matrix", matrix), ("Codes", lines)]:
            if block not in (LATTICE / f"{name}.lean").read_text(encoding="utf-8"):
                raise ValueError(f"Certificate {s} differs from {name}.lean")
    vectors = list(enumerate_vectors(scale, rows))
    counts = [len(vectors)]
    for k, row in projections.items():
        vectors = [
            x for x in vectors
            if (19_999_900 if k == 1 else -23_030_400) < sum(map(math.prod, zip(x, row))) < 23_030_400
        ]
        counts.append(len(vectors))
    (winner,) = vectors
    code = sum((z + 2) * RADIX**i for i, z in enumerate(winner))
    if str(code) not in (LATTICE / "Codes.lean").read_text(encoding="utf-8"):
        raise ValueError(f"Unexpected candidate {winner}")
    print(f"Case {s}  {counts}  {winner}")


if __name__ == "__main__":
    sys.stdout.reconfigure(encoding="utf-8")
    for case in range(2):
        reproduce(case)
