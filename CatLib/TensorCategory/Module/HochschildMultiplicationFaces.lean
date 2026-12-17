/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:20:38 +08:00
-/
module

public import CatLib.TensorCategory.Module.HochschildExteriorCoherence
public import CatLib.TensorCategory.Module.HochschildTensorIdentity

/-! # Iterated multiplication respects every bar face -/

@[expose] public section
noncomputable section
namespace CatLib.InternalHochschild
open CategoryTheory MonoidalCategory MonObj
set_option backward.isDefEq.respectTransparency false
variable {C : Type*} [Category* C] [MonoidalCategory C] (A : Mon C)

private theorem merge_two {W : C} (f : W ⟶ A.X) :
    ((α_ A.X A.X W).inv ≫ μ[A.X] ▷ W) ≫ A.X ◁ f ≫ μ[A.X] =
      A.X ◁ (A.X ◁ f ≫ μ[A.X]) ≫ μ[A.X] := by
  rw [Category.assoc, ← whisker_exchange_assoc, ← associator_inv_naturality_right_assoc]
  simp only [whiskerLeft_comp,Category.assoc]
  rw [MonObj.mul_assoc,Iso.inv_hom_id_assoc]

theorem mergeFace_multiplyWord (n : ℕ) (i : Fin (n+1)) :
    mergeFace A n i ≫ multiplyWord A (n+1) = multiplyWord A (n+2) := by
  induction n with
  | zero =>
    obtain ⟨i,hi⟩ := i
    obtain rfl : i = 0 := by omega
    exact merge_two A (multiplyWord A 0)
  | succ n ih =>
    obtain ⟨i,hi⟩ := i
    cases i with
    | zero => exact merge_two A (multiplyWord A (n+1))
    | succ i =>
      change A.X ◁ mergeFace A n ⟨i,by omega⟩ ≫ A.X ◁ multiplyWord A (n+1) ≫ μ[A.X] = _
      rw [← Category.assoc,← whiskerLeft_comp,ih]
      rfl

theorem splitLast_multiplyWord (n : ℕ) :
    (splitLast A n).hom ≫ multiplyWord A n ▷ A.X ≫ μ[A.X] = multiplyWord A (n+1) := by
  induction n with
  | zero =>
    change ((ρ_ _).hom ≫ (λ_ _).inv) ≫ η[A.X] ▷ A.X ≫ μ[A.X] = A.X ◁ η[A.X] ≫ μ[A.X]
    simp [Category.assoc]
  | succ n ih =>
    rw [splitLast_succ]
    change (_ ≫ (α_ A.X (power A n) A.X).inv) ≫ (A.X ◁ multiplyWord A n ≫ μ[A.X]) ▷ A.X ≫ μ[A.X] = _
    rw [comp_whiskerRight,Category.assoc,Category.assoc,← associator_inv_naturality_middle_assoc, MonObj.mul_assoc]
    simp only [Iso.inv_hom_id_assoc]
    rw [← whiskerLeft_comp_assoc,← whiskerLeft_comp_assoc,Category.assoc,ih]
    rfl

end CatLib.InternalHochschild
