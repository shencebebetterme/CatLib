/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.LinearAlgebra.IntegralForm.Congruence
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-! # Discriminant group and pairing of an integral matrix

The values of the rational inverse pairing on integral vectors are
integral on the relations. A nonsingular matrix presents a finite group
of order equal to the absolute value of its determinant.
-/

@[expose] public section
noncomputable section
namespace Matrix

open scoped Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- An integer vector with rational entries. -/
def ratCastVec (y : n → ℤ) : n → ℚ := fun i => y i

omit [Fintype n] [DecidableEq n] in
theorem ratCastVec_add (y z : n → ℤ) : ratCastVec (y + z) = ratCastVec y + ratCastVec z := by
  ext i; simp [ratCastVec]

omit [Fintype n] [DecidableEq n] in
theorem ratCastVec_mulVec {m : Type*} [Fintype m] (M : Matrix n m ℤ) (z : m → ℤ) :
    ratCastVec (M *ᵥ z) = M.map (Int.cast : ℤ → ℚ) *ᵥ ratCastVec z := by
  ext i; simp [ratCastVec, mulVec, dotProduct]

/-- The form `y, z ↦ y A⁻¹ z` of an integer matrix on integer vectors. -/
def dualPairing (A : Matrix n n ℤ) (y z : n → ℤ) : ℚ :=
  ratCastVec y ⬝ᵥ (A.map (Int.cast : ℤ → ℚ))⁻¹ *ᵥ ratCastVec z

theorem dualPairing_add_left (A : Matrix n n ℤ) (x y z : n → ℤ) :
    dualPairing A (x + y) z = dualPairing A x z + dualPairing A y z := by
  simp [dualPairing, ratCastVec_add, add_dotProduct]

theorem dualPairing_add_right (A : Matrix n n ℤ) (x y z : n → ℤ) :
    dualPairing A x (y + z) = dualPairing A x y + dualPairing A x z := by
  simp [dualPairing, ratCastVec_add, mulVec_add, dotProduct_add]

theorem dualPairing_comm {A : Matrix n n ℤ} (hA : A.IsSymm) (y z : n → ℤ) :
    dualPairing A y z = dualPairing A z y := by
  rw [dualPairing, dualPairing, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm,
    transpose_nonsing_inv, (hA.map (Int.cast : ℤ → ℚ)).eq]

theorem isUnit_det_map_intCast_rat {A : Matrix n n ℤ} (h : A.det ≠ 0) :
    IsUnit (A.map (Int.cast : ℤ → ℚ)).det := by
  rw [isUnit_iff_ne_zero, show (A.map (Int.cast : ℤ → ℚ)).det = (A.det : ℚ) from
    (RingHom.map_det (Int.castRingHom ℚ) A).symm]
  exact_mod_cast h

theorem dualPairing_mulVec_right {A : Matrix n n ℤ} (h : A.det ≠ 0) (y z : n → ℤ) :
    dualPairing A y (A *ᵥ z) = ((y ⬝ᵥ z : ℤ) : ℚ) := by
  rw [dualPairing, ratCastVec_mulVec, mulVec_mulVec, nonsing_inv_mul _ (isUnit_det_map_intCast_rat h), one_mulVec]
  simp [ratCastVec, dotProduct]

omit [Fintype n] [DecidableEq n] in
/-- An integer multiple of an integer vector, with rational entries. -/
theorem ratCastVec_smul (c : ℤ) (y : n → ℤ) : ratCastVec (c • y) = (c : ℚ) • ratCastVec y := by
  ext i; simp [ratCastVec]

/-- The pairing is linear in integer factors on the left. -/
theorem dualPairing_smul_left (A : Matrix n n ℤ) (c : ℤ) (y z : n → ℤ) :
    dualPairing A (c • y) z = c * dualPairing A y z := by
  rw [dualPairing, dualPairing, ratCastVec_smul, smul_dotProduct, smul_eq_mul]

/-- The pairing is linear in integer factors on the right. -/
theorem dualPairing_smul_right (A : Matrix n n ℤ) (c : ℤ) (y z : n → ℤ) :
    dualPairing A y (c • z) = c * dualPairing A y z := by
  rw [dualPairing, dualPairing, ratCastVec_smul, mulVec_smul, dotProduct_smul, smul_eq_mul]

/-- The cokernel of an integer matrix on integer vectors. -/
abbrev integralCokernel (A : Matrix n n ℤ) : Type _ := (n → ℤ) ⧸ LinearMap.range A.mulVecLin

theorem injective_mulVecLin {A : Matrix n n ℤ} (h : A.det ≠ 0) :
    Function.Injective A.mulVecLin := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  exact eq_zero_of_mulVec_eq_zero h (by simpa using hv)

/-- The order of the cokernel of a non-singular matrix is the size of its determinant. -/
theorem natCard_integralCokernel {A : Matrix n n ℤ} (h : A.det ≠ 0) :
    Nat.card (integralCokernel A) = A.det.natAbs := by
  rw [← Submodule.natAbs_det_equiv _ (LinearEquiv.ofInjective _ (injective_mulVecLin h))]
  refine congrArg Int.natAbs ?_
  rw [← LinearMap.det_toLin' A]
  exact congrArg LinearMap.det (LinearMap.ext fun x => by simp [Matrix.toLin'_apply])

theorem finite_integralCokernel {A : Matrix n n ℤ} (h : A.det ≠ 0) : Finite (integralCokernel A) :=
  Nat.finite_of_card_ne_zero (by rw [natCard_integralCokernel h]; exact Int.natAbs_ne_zero.2 h)

omit [DecidableEq n] in
theorem mem_range_mulVecLin {A : Matrix n n ℤ} {y : n → ℤ} :
    y ∈ LinearMap.range A.mulVecLin ↔ ∃ z, A *ᵥ z = y := by simp

end Matrix
