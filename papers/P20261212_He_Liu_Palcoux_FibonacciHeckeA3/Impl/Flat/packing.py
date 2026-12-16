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
