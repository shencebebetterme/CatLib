/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Duality.DualPairings

/-! # The double dual of an evaluation -/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits
namespace CatLib.FusionCenter
set_option backward.isDefEq.respectTransparency false

section Cap
variable {C : Type*} [Category* C] [MonoidalCategory C] [RightRigidCategory C]
attribute [local instance 2000] RightRigidCategory.rightDual

/-- Double duality preserves the evaluation through its canonical tensor and
unit comparisons. -/
theorem doubleDual_evaluation (X : C) :
    (doubleDualTensor (Xᘁ : C) X).hom ≫ (doubleDual C).map (ε_ X (Xᘁ)) =
      ε_ ((Xᘁ : C)ᘁ : C) (((Xᘁ : C)ᘁ : C)ᘁ) ≫ (doubleDualUnit (C := C)).hom := by
  let D := (Xᘁ : C)
  let B := (Dᘁ : C)
  let u := unitRightDual (C := C)
  let t := rightDualTensorIso D X
  let v := rightDualTensorIso D B
  have cap : (ε_ X D)ᘁ ≫ t.hom = u.hom ≫ η_ D B :=
    (rightMate_with_pairings (RightRigidCategory.rightDual _) hasRightDualTensor
      (RightRigidCategory.rightDual _) hasRightDualUnit (ε_ X D)).trans
        (u.hom ≫= tensorPairing_capMate X D B)
  have cup : (η_ D B)ᘁ ≫ u.hom = v.hom ≫ ε_ B (Bᘁ) :=
    (rightMate_with_pairings (RightRigidCategory.rightDual _) hasRightDualUnit
      (RightRigidCategory.rightDual _) hasRightDualTensor (η_ D B)).trans
        (v.hom ≫= tensorPairing_cupMate D B (Bᘁ : C))
  have h := congrArg rightAdjointMate cap
  simp only [comp_rightAdjointMate] at h
  have eq : v.inv ≫ (η_ D B)ᘁ = ε_ B (Bᘁ) ≫ u.inv := by
    apply (cancel_mono u.hom).mp
    simp [Category.assoc, cup]
  change (v.inv ≫ t.homᘁ) ≫ ((ε_ X D)ᘁ)ᘁ = ε_ B (Bᘁ) ≫ u.inv ≫ u.homᘁ
  rw [Category.assoc, h, ← Category.assoc, eq, Category.assoc]

/-- Evaluation intertwines a lift and the inverse transpose on its dual. -/
theorem lift_dual_cap {X : C} (s : X ≅ (doubleDual C).obj X) :
    ε_ X (Xᘁ) ≫ (doubleDualUnit (C := C)).hom =
      ((s.invᘁ ⊗ₘ s.hom) ≫ (doubleDualTensor (Xᘁ : C) X).hom) ≫
        (doubleDual C).map (ε_ X (Xᘁ)) := by
  rw [Category.assoc, doubleDual_evaluation, ← Category.assoc]
  apply congrArg (· ≫ _)
  rw [tensorHom_def', Category.assoc]
  change ε_ X (Xᘁ) = (Xᘁ : C) ◁ s.hom ≫ s.invᘁ ▷ (doubleDual C).obj X ≫
    ε_ ((doubleDual C).obj X) (((doubleDual C).obj X)ᘁ)
  rw [rightAdjointMate_comp_evaluation s.inv,
    ← whiskerLeft_comp_assoc, Iso.hom_inv_id, whiskerLeft_id, Category.id_comp]

end Cap

end CatLib.FusionCenter
