/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Burau/RowReduced, Burau/Transposed.
-/
module

public import CatLib.BraidGroup.Burau.Basic
public import CatLib.BraidGroup.Mirror
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section

/-!
# The reduced Burau representation in row form

There is a second common way of writing the reduced Burau representation, in which the matrix
of a generator differs from the identity matrix in one row instead of in one column.

## Main definitions

* `Burau.rowReducedGeneratorMatrix m i`: the matrix of the Artin generator `σ i` in row form.
* `Burau.rowReducedBurau m`: the reduced Burau representation in row form.

The matrix of a generator in row form is the transpose of the matrix in column form, conjugated
by the diagonal matrix of alternating signs; this gives the braid relations.
-/

open LaurentPolynomial Matrix

namespace CatLib.Burau

/-- The matrix of the Artin generator `σ i` of the braid group on `m` strands in the row form
of the reduced Burau representation. It is the identity matrix of size `m - 1`, except for its
row `i`, which has the entries `t`, `-t`, `1` in the columns `i - 1`, `i`, `i + 1`, as far as
these columns exist, and `0` elsewhere. -/
noncomputable def rowReducedGeneratorMatrix (m : ℕ) (i : Fin (m - 1)) :
    Matrix (Fin (m - 1)) (Fin (m - 1)) (LaurentPolynomial ℤ) :=
  Matrix.of fun k l : Fin (m - 1) =>
    if k = i then
      if l.val + 1 = i.val then T 1 else if l = i then -T 1
      else if l.val = i.val + 1 then 1 else 0
    else if k = l then 1 else 0

/-- The diagonal matrix with the alternating entries `1, -1, 1, …`. -/
noncomputable def alternatingSigns (k : ℕ) : Matrix (Fin k) (Fin k) (LaurentPolynomial ℤ) :=
  Matrix.diagonal fun a => (-1) ^ a.val

/-- The matrix of alternating signs is its own inverse. -/
theorem alternatingSigns_mul_self (k : ℕ) : alternatingSigns k * alternatingSigns k = 1 := by
  rw [alternatingSigns, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  exact congrArg Matrix.diagonal (funext fun a => by rw [← mul_pow]; simp)

/-- Transposition followed by conjugation with the alternating signs reverses products. -/
theorem alternatingSigns_transpose_mul {k : ℕ}
    (A B : Matrix (Fin k) (Fin k) (LaurentPolynomial ℤ)) :
    alternatingSigns k * (A * B)ᵀ * alternatingSigns k =
      alternatingSigns k * Bᵀ * alternatingSigns k *
        (alternatingSigns k * Aᵀ * alternatingSigns k) := by
  simp only [Matrix.transpose_mul, mul_assoc]
  rw [← mul_assoc (alternatingSigns k) (alternatingSigns k), alternatingSigns_mul_self, one_mul]

/-- The matrix of a generator in row form is the transpose of its matrix in column form,
conjugated by the alternating signs. -/
theorem rowReducedGeneratorMatrix_eq_transpose (m : ℕ) (i : Fin (m - 1)) :
    rowReducedGeneratorMatrix m i =
      alternatingSigns (m - 1) * (reducedGeneratorMatrix m i)ᵀ * alternatingSigns (m - 1) := by
  refine Matrix.ext fun k l => ?_
  rw [alternatingSigns, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply]
  simp only [rowReducedGeneratorMatrix, reducedGeneratorMatrix, reducedMat, Matrix.of_apply]
  have hsq : ∀ a : ℕ, ((-1 : LaurentPolynomial ℤ) ^ a) * (-1) ^ a = 1 := fun a => by
    rw [← mul_pow]; simp
  by_cases hk : k = i
  · subst hk
    by_cases h1 : l.val + 1 = k.val
    · simp only [ite_true, ← h1, pow_succ]
      linear_combination (-(T 1 : LaurentPolynomial ℤ)) * hsq l.val
    · by_cases h2 : l = k
      · subst h2
        simp only [ite_true, ite_eq_right h1]
        linear_combination (T 1 : LaurentPolynomial ℤ) * hsq l.val
      · by_cases h3 : l.val = k.val + 1
        · simp only [ite_true, ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
          rw [h3, pow_succ]
          linear_combination (-1 : LaurentPolynomial ℤ) * hsq k.val
        · simp [h1, h2, h3]
  · simp only [ite_eq_right hk]
    by_cases h : k = l
    · subst h
      simpa using (hsq k.val).symm
    · simp [h, Ne.symm h]

/-- The matrix of a generator in row form is invertible. -/
theorem isUnit_rowReducedGeneratorMatrix (m : ℕ) (i : Fin (m - 1)) :
    IsUnit (rowReducedGeneratorMatrix m i) := by
  have hs : IsUnit (alternatingSigns (m - 1)) :=
    ⟨⟨_, _, alternatingSigns_mul_self _, alternatingSigns_mul_self _⟩, rfl⟩
  have hc : IsUnit (reducedGeneratorMatrix m i)ᵀ := by
    rw [Matrix.isUnit_transpose]
    exact isUnit_reducedGeneratorMatrix m i
  rw [rowReducedGeneratorMatrix_eq_transpose]
  exact (hs.mul hc).mul hs

/-- The matrices in row form of two generators that are not neighbours commute. -/
theorem rowReducedGeneratorMatrix_comm (m : ℕ) (i j : Fin (m - 1)) (h : i.val + 2 ≤ j.val) :
    rowReducedGeneratorMatrix m i * rowReducedGeneratorMatrix m j =
      rowReducedGeneratorMatrix m j * rowReducedGeneratorMatrix m i := by
  simp only [rowReducedGeneratorMatrix_eq_transpose, ← alternatingSigns_transpose_mul]
  rw [reducedGeneratorMatrix, reducedGeneratorMatrix, reducedMat_comm (T 1) i j h]

/-- The matrices in row form of two neighbouring generators satisfy the braid relation. -/
theorem rowReducedGeneratorMatrix_braid (m : ℕ) (i j : Fin (m - 1)) (h : i.val + 1 = j.val) :
    rowReducedGeneratorMatrix m i * rowReducedGeneratorMatrix m j * rowReducedGeneratorMatrix m i =
      rowReducedGeneratorMatrix m j * rowReducedGeneratorMatrix m i *
        rowReducedGeneratorMatrix m j := by
  simp only [rowReducedGeneratorMatrix_eq_transpose, ← alternatingSigns_transpose_mul]
  rw [← mul_assoc (reducedGeneratorMatrix m i), reducedGeneratorMatrix,
    reducedGeneratorMatrix, reducedMat_braid (T 1) i j h,
    mul_assoc (reducedMat (T 1) j)]

/-- The reduced Burau representation of the braid group on `m` strands in row form: the
homomorphism to the invertible matrices of size `m - 1` over the integral Laurent polynomials
in `t` that sends the generator `σ i` to the identity matrix with its row `i` replaced by the
row with `t`, `-t`, `1` in the columns `i - 1`, `i`, `i + 1`. On five strands the image of
the `k`th generator is the identity matrix with its `k`th row replaced by the `k`th of the rows
`(-t, 1, 0, 0)`, `(t, -t, 1, 0)`, `(0, t, -t, 1)`, `(0, 0, t, -t)`. It is the transpose of
`Burau.reducedBurau`, read along the reversed word and conjugated by alternating signs, and it
is the Burau representation restricted to an invariant submodule of rank `m - 1`.

See more: cdm-vassiliev-book p.38
Convention: sources differ in the basis; here it is t^(−l) (t e_l − e_{l+1}), the book's with x = t rescaled, so the matrices are conjugate to the book's by a diagonal of powers of t and row i is (t, −t, 1) for (1, −x, x); indices start at 0; end rows are cut off.
-/
noncomputable def rowReducedBurau (m : ℕ) :
    CatLib.ArtinBraid.GroupOn m →* GL (Fin (m - 1)) (LaurentPolynomial ℤ) :=
  CatLib.ArtinBraid.GroupOn.lift (fun i => (isUnit_rowReducedGeneratorMatrix m i).unit)
    (fun i j h => Units.ext (rowReducedGeneratorMatrix_comm m i j h))
    (fun i j h => Units.ext (rowReducedGeneratorMatrix_braid m i j h))

end CatLib.Burau

/-!
# The two forms of the reduced Burau representation

The row form of the matrix of a generator is `D Mᵀ D`, for the matrix `M` of the column form
`Burau.reducedBurau` and the diagonal matrix `D` of alternating signs. Transposition reverses
products, so the matrix of a braid in row form is obtained from the matrix of the reversed braid
in column form.

## Main statements

* `CatLib.ArtinBraid.GroupOn.unop_reverse_unop_reverse`: reversal of braids is an involution.
* `Burau.rowReducedBurau_val_eq_transpose_reverse`: the matrix of a braid in row form.
* `Burau.rowReducedBurau_eq_one_iff_reverse`: the kernel of the row form is the reversed kernel.
-/

open LaurentPolynomial MulOpposite

namespace CatLib.Burau

open Matrix CatLib.ArtinBraid.GroupOn

variable {m : ℕ}

/-- The matrix of a braid in row form is `D Nᵀ D`, with `N` the reduced Burau matrix of the
reversed braid and `D` the matrix of alternating signs. -/
theorem rowReducedBurau_val_eq_transpose_reverse (β : CatLib.ArtinBraid.GroupOn m) :
    (rowReducedBurau m β).val = alternatingSigns (m - 1) *
      (reducedBurau m (reverse m β).unop).valᵀ * alternatingSigns (m - 1) := by
  induction β using CatLib.ArtinBraid.induction with
  | one => simp [alternatingSigns_mul_self]
  | gen i =>
    simp only [← show σ i = CatLib.ArtinBraid.generator _ i from rfl]
    rw [reverse_σ, unop_op, reducedBurau_σ_val, rowReducedBurau, lift_σ, IsUnit.unit_spec,
      rowReducedGeneratorMatrix_eq_transpose]
  | inv β h =>
    rw [map_inv, map_inv, unop_inv, map_inv]
    apply Units.inv_eq_of_mul_eq_one_right
    rw [h, ← alternatingSigns_transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      Matrix.transpose_one, mul_one, alternatingSigns_mul_self]
  | mul β γ h₁ h₂ =>
    rw [map_mul, map_mul, unop_mul, map_mul, Units.val_mul, Units.val_mul,
      alternatingSigns_transpose_mul, h₁, h₂]

/-- The kernel of the row form is the reversed kernel of the reduced Burau representation. -/
theorem rowReducedBurau_eq_one_iff_reverse (β : CatLib.ArtinBraid.GroupOn m) :
    rowReducedBurau m β = 1 ↔ reducedBurau m (reverse m β).unop = 1 := by
  rw [Units.ext_iff, Units.ext_iff, rowReducedBurau_val_eq_transpose_reverse, Units.val_one]
  constructor
  · intro h
    have h' := congrArg (fun A => alternatingSigns (m - 1) * A * alternatingSigns (m - 1)) h
    simp only [Matrix.mul_assoc, alternatingSigns_mul_self, mul_one] at h'
    rw [← Matrix.mul_assoc, alternatingSigns_mul_self, one_mul] at h'
    exact Matrix.transpose_eq_one.mp h'
  · intro h
    rw [h, Matrix.transpose_one, mul_one, alternatingSigns_mul_self]

end CatLib.Burau
