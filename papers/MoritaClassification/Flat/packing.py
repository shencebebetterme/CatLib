"""Write exact integral column data from the authors' phi_matrix.Matrix format.

Read the Lean proof in Storage.lean for the decoding convention. The matrix
entries are in the basis 1, phi, i, phi*i and share one positive denominator.
"""


def column(channels, bits):
    bias = 1 << (bits - 1)

    def packed(digits):
        return hex(sum((int(x) + bias) << (bits * i) for i, x in enumerate(digits)))

    return "⟨" + ",".join(packed(v) for v in channels) + "⟩"


def width(channels):
    return 1 + max((abs(int(x)).bit_length() for v in channels for x in v.flat), default=0)


def vector(entries):
    return "![" + ",\n      ".join(entries) + "]"


def matrix(mat, den=None):
    """Lean expression of type Flat.Mat rows cols. Optional larger denominator."""
    if mat.iszero():
        return "Mat.zero"
    if den is None:
        den = mat.den
    assert den > 0 and den % mat.den == 0
    data = [v * (den // mat.den) for v in mat.v]
    bits = width(data)
    cols = vector(column([v[:, j] for v in data], bits) for j in range(mat.shape[1]))
    return f"Mat.read {den} {bits} {cols}"
