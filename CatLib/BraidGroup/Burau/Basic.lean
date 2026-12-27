/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Burau/Basic, Burau/Rep.
-/
module

public import CatLib.BraidGroup.Burau.Reduction
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

@[expose] public section

open LaurentPolynomial

namespace CatLib.Burau

/-- The reduced Burau matrix of the Artin generator `σ i` of the braid group on `m` strands. It
is the identity matrix of size `m - 1`, except for its column `i`, which has the entry `-t` in
the rows `i - 1` and `i` and the entry `-1` in the row `i + 1`, as far as these rows exist. -/
noncomputable def reducedGeneratorMatrix (m : ℕ) (i : Fin (m - 1)) :
    Matrix (Fin (m - 1)) (Fin (m - 1)) (LaurentPolynomial ℤ) :=
  reducedMat (T 1) i

/-- The reduced Burau matrix of a generator is invertible. -/
theorem isUnit_reducedGeneratorMatrix (m : ℕ) (i : Fin (m - 1)) :
    IsUnit (reducedGeneratorMatrix m i) := by
  exact isUnit_reducedMat (isUnit_T (R := ℤ) 1).unit i

/-- The reduced Burau representation of the braid group on `m` strands: the homomorphism to
the invertible matrices of size `m - 1` over the integral Laurent polynomials in `t` that
sends the generator `σ i` to the identity matrix with its column `i` replaced by the column
with `-t` in the rows `i - 1` and `i` and `-1` in the row `i + 1`. For a generator that is
neither the first nor the last, this is the matrix `I ⊕ N ⊕ I` for the three-by-three matrix
`N` with rows `(1, -t, 0)`, `(0, -t, 0)`, `(0, -1, 1)`, whose middle entry `-t` sits in the
row and column `i`.

See more: birman-brendle-braids-survey p.46
Convention: generators are numbered from 0, so `σ i` is the σ_{i+1} of the source and the middle entry `-t` of its block is in the row and column `i` (counted from 0); the matrices have size `m - 1`, and for the first and the last generator the block is cut off at the border of the matrix.
-/
noncomputable def reducedBurau (m : ℕ) :
    CatLib.ArtinBraid.GroupOn m →* GL (Fin (m - 1)) (LaurentPolynomial ℤ) :=
  CatLib.ArtinBraid.GroupOn.lift (fun i => (isUnit_reducedGeneratorMatrix m i).unit)
    (fun i j h => Units.ext (reducedMat_comm (T 1) i j h))
    (fun i j h => Units.ext (reducedMat_braid (T 1) i j h))


variable {m : ℕ}

/-- The reduced Burau matrix of a generator, as an invertible matrix. -/
theorem reducedBurau_σ (i : Fin (m - 1)) :
    reducedBurau m (CatLib.ArtinBraid.GroupOn.σ i) = (isUnit_reducedGeneratorMatrix m i).unit :=
  by simp [reducedBurau]

/-- The reduced Burau matrix of a generator. -/
theorem reducedBurau_σ_val (i : Fin (m - 1)) :
    (reducedBurau m (CatLib.ArtinBraid.GroupOn.σ i) :
      Matrix (Fin (m - 1)) (Fin (m - 1)) (LaurentPolynomial ℤ)) =
      reducedGeneratorMatrix m i := by
  rw [reducedBurau_σ]
  rfl

end CatLib.Burau
