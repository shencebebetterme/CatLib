"""Exact finite calculations for the independent review of papers 4 and 15.

Run with Python 3.10+ from the project root. No third-party packages are needed.
"""

from itertools import product
from math import gcd


def cartan(kind):
    """Rows are simple roots in Dynkin coordinates. Return also a denominator
    for weight pairings and the squared root lengths scaled by denominator/2.
    """
    family, rank = kind[0], int(kind[1:])
    a = [[2 * (i == j) for j in range(rank)] for i in range(rank)]
    end = rank - 1 if family in "DE" else rank
    for i in range(1, end):
        a[i][i - 1] = a[i - 1][i] = -1
    if family in "DE":
        branch = rank - 3 if family == "D" else 2
        a[-1][branch] = a[branch][-1] = -1
        den = (4 if rank % 2 else 2) if family == "D" else 9 - rank
        return a, den, [den] * rank
    assert family in "CG"
    den = 2 if family == "C" else 3
    a[-1][-2] = -den
    return a, den, [1] * (rank - 1) + [den]


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def roots(a):
    """Generate the positive roots in the simple-root basis."""
    n = len(a)
    pending = [tuple(int(i == j) for i in range(n)) for j in range(n)]
    seen = set(pending)
    columns = list(zip(*a))
    while pending:
        r = pending.pop()
        for i, col in enumerate(columns):
            s = list(r)
            s[i] -= dot(r, col)
            if s[i] >= 0 and tuple(s) not in seen:
                pending.append(tuple(s))
                seen.add(tuple(s))
    return seen


def labels(marks, level):
    """Regular alcove points in shifted Dynkin coordinates."""
    if not marks:
        yield ()
        return
    for i in range(level // marks[0] + 1):
        for rest in labels(marks[1:], level - i * marks[0]):
            yield (i + 1, *rest)


def fold(point, a, theta, marks, kappa):
    """Use finite simple reflections and the reflection in the top wall."""
    while True:
        if min(point) < 0:
            i = point.index(min(point))
            height, root = point[i], a[i]
        else:
            height, root = dot(point, marks) - kappa, theta
            if height <= 0:
                assert height < 0 and min(point) > 0
                return point
        point = tuple(x - height * y for x, y in zip(point, root))


def cyclotomic(n):
    """Coefficients in ascending order, by exact division of X^n - 1."""
    p = [-1] + [0] * (n - 1) + [1]
    for d in range(1, n):
        if n % d:
            continue
        factor = cyclotomic(d)
        quotient = [0] * (len(p) - len(factor) + 1)
        for i in reversed(range(len(quotient))):
            quotient[i] = p[i + len(factor) - 1]
            for j, c in enumerate(factor):
                p[i + j] -= quotient[i] * c
        assert not any(p)
        p = quotient
    return p


def denominator(heights, order, power, phi):
    """Squared Weyl denominator, first mod X^order - 1, then mod Phi_order."""
    p = [1] + [0] * (order - 1)
    for h in heights:
        m = h * power
        p = [2 * x - p[(i + m) % order] - p[(i - m) % order]
             for i, x in enumerate(p)]
    for i in reversed(range(len(p) - len(phi) + 1)):
        c = p[i + len(phi) - 1]
        for j, b in enumerate(phi):
            p[i + j] -= c * b
    return p


def fields(kind, level):
    a, den, lengths = cartan(kind)
    positive = roots(a)
    highest = max(positive, key=sum)
    theta = [dot(highest, col) for col in zip(*a)]
    marks = [r * d // den for r, d in zip(highest, lengths)]
    kappa = level + 1 + sum(marks)
    order = den * kappa
    points = list(labels(marks, level))
    heights = [dot(r, lengths) for r in positive]
    phi = cyclotomic(order)
    vacuum = denominator(heights, order, 1, phi)
    k0, k1, verlinde = [], [], []
    for u in range(1, order):
        if gcd(u, order) != 1:
            continue
        if denominator(heights, order, u, phi) == vacuum:
            k0.append(u)
        for i, point in enumerate(points):
            if fold(tuple(u * x for x in point), a, theta, marks, kappa) != point:
                break
            if i == 0:
                k1.append(u)
        else:
            verlinde.append(u)
    assert set(verlinde) <= set(k1) <= set(k0)
    degrees = tuple((len(phi) - 1) // len(g) for g in (k0, k1, verlinde))
    print(kind, level, "order", order, "rank", len(points), "degrees", degrees,
          "fixing K0, K1, L", k0, k1, verlinde)
    return degrees, k0, k1, verlinde


def pentagon():
    # Two low bits for the quotient, two high bits for the isotropic subgroup.
    # Every scalar is a sign. Arithmetic on its exponent is XOR.
    def j(a, b):
        return int((a, b) == (1, 4))

    def assoc(a, b, c):
        return j(b, c) ^ j(a ^ b, c) ^ j(a, b ^ c) ^ j(a, b)

    def cross(a, b):
        return ((a >> 2) & b).bit_count() % 2 ^ j(a, b) ^ j(b, a)

    def s(x):
        return x ^ (4 if x == 3 else 0)

    def carry(x, y):
        return s(x) ^ s(y) ^ s(x ^ y)

    def beta(x, y, z, repair):
        u, v = carry(x, y), carry(y, z)
        w, t = carry(x ^ y, z), carry(x, y ^ z)
        r = s(x ^ y ^ z)
        value = (assoc(s(x), s(y), s(z)) ^ assoc(u, s(x ^ y), s(z))
                 ^ cross(s(x ^ y) ^ s(z), u) ^ assoc(s(x), s(y ^ z), v)
                 ^ cross(s(x ^ y), u))
        if repair:
            value ^= assoc(r, t, v) ^ assoc(r, w, u)
        return (-1) ** value

    for repair in (False, True):
        failures = 0
        for x, y, z, w in product(range(4), repeat=4):
            left = beta(x ^ y, z, w, repair), beta(x, y, z ^ w, repair)
            right = (beta(y, z, w, repair), beta(x, y ^ z, w, repair),
                     beta(x, y, z, repair))
            if (x, y, z, w) == (1, 1, 2, 2):
                print("repair", repair, "witness", left, right)
            failures += left[0] * left[1] != right[0] * right[1] * right[2]
        print("failures", failures, "of 256")
        assert failures == (0 if repair else 32)


if __name__ == "__main__":
    expected = {
        ("C2", 2): (1, 2, 2),
        ("C2", 4): (3, 3, 3),
        ("C3", 3): (3, 3, 3),
        ("C4", 2): (3, 3, 3),
        ("D4", 4): (2, 2, 4),
        ("D5", 3): (5, 5, 20),
        ("E6", 2): (3, 3, 6),
        ("E6", 3): (2, 2, 12),
        ("E6", 4): (4, 4, 16),
        ("G2", 4): (2, 2, 4),
        ("E7", 2): (2, 4, 4),
        ("E8", 2): (1, 2, 2),
    }
    for case, target in expected.items():
        degrees, k0, k1, verlinde = fields(*case)
        assert degrees == target
        if case == ("E6", 2):
            assert verlinde == [1, 13]
        if case == ("E6", 3):
            assert verlinde == [1, 19]
        if case == ("G2", 4):
            assert k0 == k1 == [1, 5, 19, 23] and verlinde == [1, 23]
    assert len(cyclotomic(60)) - 1 == 16
    pentagon()
