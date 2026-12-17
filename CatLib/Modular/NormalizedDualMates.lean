/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 03:31:28 +08:00
-/
module

public import CatLib.Modular.NormalizedSymmetry
public import CatLib.FusionCategory.Center.Pivotal
public import CatLib.CategoryTheory.Monoidal.Duality.DualBraiding

/-! # Duals of the linked pair and its bidual comparison -/

@[expose] public section
noncomputable section
namespace CatLib.BraidedFusionTrace
open CategoryTheory MonoidalCategory CatLib.FusionCenter
variable {C : Type*} [Category* C] [MonoidalCategory C] [RigidCategory C]
set_option backward.isDefEq.respectTransparency false

/-- The mate of a crossing, after reversing the tensor order, crosses the duals. -/
@[reassoc] theorem rightDualTensor_braiding [BraidedCategory C] (X Y : C) :
    ((β_ X Y).hom)ᘁ ≫ (rightDualTensorIso X Y).hom =
      (rightDualTensorIso Y X).hom ≫ (β_ (Xᘁ : C) (Yᘁ : C)).hom := by
  have e := halfBraiding_dual_tensor (X := X) (T := Y) (Center.ofBraidedObj X).2
  change ((β_ X Y).hom)ᘁ ≫ _ = _ ≫ dualCrossing (X := X) (D := Xᘁ) (Center.ofBraidedObj X).2 (Yᘁ) at e
  rw [braiding_dual_mate X (Xᘁ : C) (Yᘁ : C)]
  exact e

/-- Dualizing the double crossing reverses the order of its two colors. -/
@[reassoc] theorem rightDualTensor_doubleBraiding [BraidedCategory C] (X Y : C) :
    (doubleBraiding X Y).homᘁ ≫ (rightDualTensorIso X Y).hom =
      (rightDualTensorIso X Y).hom ≫ (doubleBraiding (Yᘁ : C) (Xᘁ : C)).hom := by
  dsimp only [doubleBraiding, Iso.trans_hom]
  rw [comp_rightAdjointMate, Category.assoc, rightDualTensor_braiding, ← Category.assoc,
    rightDualTensor_braiding, Category.assoc]

/-- The inverse mate of a product comparison is the product of the inverse mates
under the canonical reversal of tensor factors. -/
theorem rightDualTensor_comparison {X Y : C}
    (x : X ≅ (doubleDual C).obj X) (y : Y ≅ (doubleDual C).obj Y) :
    let s := (x ⊗ᵢ y) ≪≫ doubleDualTensor X Y
    let d := ((dualIso y).symm ⊗ᵢ (dualIso x).symm) ≪≫ doubleDualTensor (Yᘁ : C) (Xᘁ : C)
    s.invᘁ ≫ (doubleDual C).map (rightDualTensorIso X Y).hom =
      (rightDualTensorIso X Y).hom ≫ d.hom := by
  intro s d
  let e := rightDualTensorIso X Y
  let h := rightDualTensorIso (Yᘁ : C) (Xᘁ : C)
  let r := rightDualTensorIso ((Xᘁ : C)ᘁ : C) ((Yᘁ : C)ᘁ : C)
  have t := rightDualTensor_natural x.inv y.inv
  change (x.inv ⊗ₘ y.inv)ᘁ ≫ r.hom = e.hom ≫ (y.invᘁ ⊗ₘ x.invᘁ) at t
  change ((e.invᘁ ≫ h.hom) ≫ (x.inv ⊗ₘ y.inv))ᘁ ≫ (doubleDual C).map e.hom =
    e.hom ≫ (y.invᘁ ⊗ₘ x.invᘁ) ≫ r.inv ≫ h.homᘁ
  rw [comp_rightAdjointMate, comp_rightAdjointMate, Category.assoc, Category.assoc,
    ← Category.assoc e.hom, ← t, Category.assoc, Iso.hom_inv_id_assoc]
  change _ ≫ _ ≫ (doubleDual C).map e.inv ≫ (doubleDual C).map e.hom = _
  rw [← Functor.map_comp, Iso.inv_hom_id, (doubleDual C).map_id, Category.comp_id]

end CatLib.BraidedFusionTrace
