/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 21:54:55 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.NestedEvaluationTrace
public import CatLib.CategoryTheory.Monoidal.Duality.RigidLinear
public import CatLib.CategoryTheory.Monoidal.Duality.DoubleDualTensor
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # Bending the two ends of the diagonal trace test -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.DiagonalObject
open CategoryTheory MonoidalCategory FusionCenter
open scoped MonoidalCategory
set_option backward.isDefEq.respectTransparency false

section Rigid
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
    (p : PivotalStructure C) (V : C)
attribute [local instance 2000] RightRigidCategory.rightDual

/-- The block `Vᘁ ⊗ V` is canonically self-dual after choosing a pivot. -/
def dualBlockIso : (((Vᘁ : C) ⊗ V)ᘁ : C) ≅ (Vᘁ : C) ⊗ V :=
  rightDualTensorIso (Vᘁ : C) V ≪≫ whiskerLeftIso (Vᘁ : C) (p.iso.app V).symm

theorem dualTestColumn_cap :
    dualTestColumn (ε_ V (Vᘁ)) ≫ (rightDualTensorIso (Vᘁ : C) V).hom =
      η_ (Vᘁ : C) ((Vᘁ : C)ᘁ) := by
  have cap : (ε_ V (Vᘁ))ᘁ ≫ (rightDualTensorIso (Vᘁ : C) V).hom =
      unitRightDual.hom ≫ η_ (Vᘁ : C) ((Vᘁ : C)ᘁ) := by
    exact (rightMate_with_pairings (RightRigidCategory.rightDual _) hasRightDualTensor
      (RightRigidCategory.rightDual _) hasRightDualUnit (ε_ V (Vᘁ))).trans
        (unitRightDual.hom ≫= tensorPairing_capMate V (Vᘁ : C) ((Vᘁ : C)ᘁ : C))
  rw [dualTestColumn, Category.assoc, cap, Iso.inv_hom_id_assoc]

/-- The identification `ξ_fᘁ = u_f` of §8.2. -/
@[reassoc]
theorem dualTestColumn_diagonalRow (f : V ⟶ V) :
    dualTestColumn (diagonalRow f) ≫ (dualBlockIso p V).hom = diagonalColumn p f := by
  have h := rightDualTensor_natural (𝟙 (Vᘁ : C)) f
  rw [id_tensorHom, rightAdjointMate_id, tensorHom_id] at h
  rw [dualBlockIso, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, dualTestColumn,
    diagonalRow, comp_rightAdjointMate, Category.assoc, Category.assoc, reassoc_of% h,
    ← Category.assoc unitRightDual.inv, ← dualTestColumn, reassoc_of% (dualTestColumn_cap V)]
  rw [diagonalColumn, ← rotationCup_dinatural, rotationCup, Category.assoc, whisker_exchange]
  rfl

end Rigid

section Linear
variable (k : Type*) [Field k] {C : Type*} [Category* C] [FusionCategory k C] (V : C)

/-- Bending an endomorphism to the evaluation row. -/
def rowEquiv : (V ⟶ V) ≃ₗ[k] ((Vᘁ : C) ⊗ V ⟶ 𝟙_ C) :=
  Linear.homCongr k (Iso.refl V) (ρ_ V).symm ≪≫ₗ
    (tensorLeftHomLinearEquiv k V V (Vᘁ : C) (𝟙_ C)).symm

theorem rowEquiv_apply (f : V ⟶ V) : rowEquiv k V f = diagonalRow f := by
  change (Vᘁ : C) ◁ ((𝟙 _ ≫ f) ≫ (ρ_ V).inv) ≫ (α_ _ _ _).inv ≫
    ε_ V (Vᘁ) ▷ (𝟙_ C) ≫ (λ_ _).hom = _
  unfold diagonalRow
  monoidal

end Linear
end CatLib.Frobenius.DiagonalObject
