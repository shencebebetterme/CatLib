/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.LinearAlgebra.MatrixFamily.Intertwiner

@[expose] public section
/-!
# Kronecker products over a noncommutative star ring
-/

noncomputable section

open Matrix
open scoped Kronecker

namespace CatLib.MatrixFamily

variable {ι κ : Type*} in
/-- An algebra morphism fixes scalar matrices. -/
theorem map_scalarMat {B B' : Type*} [Ring B] [Algebra ℂ B] [Ring B'] [Algebra ℂ B']
    {F : Type*} [FunLike F B B'] [AlgHomClass F ℂ B B'] (φ : F) (T : Matrix κ ι ℂ) :
    (scalarMat B T).map φ = scalarMat B' T := by
  ext i j
  exact AlgHomClass.commutes φ _

section Kronecker

variable {R : Type*} [Semiring R] {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [DecidableEq κ]

/-- A Kronecker product over a noncommutative ring factors through the two embeddings. -/
theorem kronecker_eq_mul (v : Matrix ι ι R) (w : Matrix κ κ R) :
    v ⊗ₖ w = (v ⊗ₖ (1 : Matrix κ κ R)) * ((1 : Matrix ι ι R) ⊗ₖ w) := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply]

variable (R κ) in
/-- The embedding `v ↦ v ⊗ 1`. -/
def kroneckerLeft : Matrix ι ι R →* Matrix (ι × κ) (ι × κ) R where
  toFun v := v ⊗ₖ (1 : Matrix κ κ R)
  map_one' := by
    ext ⟨i, k⟩ ⟨j, l⟩
    by_cases h : k = l <;> simp [Matrix.kroneckerMap_apply, Matrix.one_apply, h]
  map_mul' v w := by
    ext ⟨i, k⟩ ⟨j, l⟩
    by_cases h : k = l <;>
      simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, h]

variable (R ι) in
/-- The embedding `w ↦ 1 ⊗ w`. -/
def kroneckerRight : Matrix κ κ R →* Matrix (ι × κ) (ι × κ) R where
  toFun w := (1 : Matrix ι ι R) ⊗ₖ w
  map_one' := by
    ext ⟨i, k⟩ ⟨j, l⟩
    by_cases h : i = j <;> simp [Matrix.kroneckerMap_apply, Matrix.one_apply, h]
  map_mul' v w := by
    ext ⟨i, k⟩ ⟨j, l⟩
    by_cases h : i = j <;>
      simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply, h]

/-- The Kronecker product of two invertible matrices is invertible. -/
theorem isUnit_kronecker {v : Matrix ι ι R} {w : Matrix κ κ R} (hv : IsUnit v) (hw : IsUnit w) :
    IsUnit (v ⊗ₖ w) := by
  rw [kronecker_eq_mul]
  exact (hv.map (kroneckerLeft R κ)).mul (hw.map (kroneckerRight R ι))

end Kronecker

end CatLib.MatrixFamily
