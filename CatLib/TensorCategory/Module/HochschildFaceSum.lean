/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:26:07 +08:00
-/
module

public import CatLib.TensorCategory.Module.HochschildInnerFaces

/-! # The signed sum of all internal Hochschild faces -/

@[expose] public section
noncomputable section
namespace CatLib.InternalHochschild
open CategoryTheory MonoidalCategory MonoidalPreadditive MonObj
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C] [MonoidalPreadditive C]
  (A : Mon C)

/-- In degree zero there are no internal faces. -/
def innerFace : (n : ℕ) → Fin n → (power A (n+1) ⟶ power A n)
  | 0, i => i.elim0
  | n+1, i => mergeFace A n i

/-- The recursive internal part of the differential is its conventional alternating sum. -/
theorem middle_eq_sum (n : ℕ) :
    middle A n = ∑ i : Fin n, ((-1 : ℤ) ^ i.val) • innerFace A n i := by
  induction n with
  | zero => simp [middle]
  | succ n ih =>
    rw [Fin.sum_univ_succ,Fin.val_zero,pow_zero,one_zsmul]
    have hz : innerFace A (n+1) 0 = (α_ A.X A.X (power A n)).inv ≫ μ[A.X] ▷ power A n := by cases n <;> rfl
    rw [hz,middle]
    rw [sub_eq_add_neg,ih,whiskerLeft_sum,← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    cases n with
    | zero => exact i.elim0
    | succ n =>
      change -(A.X ◁ (((-1 : ℤ)^i.val) • mergeFace A n i)) =
        ((-1 : ℤ)^(i.val+1)) • (A.X ◁ mergeFace A n i)
      have eq := (tensorLeft A.X).map_zsmul (f := mergeFace A n i) (r := (-1 : ℤ)^i.val)
      rw [pow_succ,mul_neg_one,neg_zsmul]
      exact congrArg Neg.neg eq

end CatLib.InternalHochschild
