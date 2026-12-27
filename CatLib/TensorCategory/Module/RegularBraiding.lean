/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 15:58:49 +08:00
-/
module

public import CatLib.TensorCategory.Module.TranslationInterchange
public import CatLib.CategoryTheory.Monoidal.RelativeCenterTensor

/-! # Detecting the braiding on the center by separating actions

The braiding on the Drinfeld center becomes the interchange on the two
factors of a product of the regular bimodule category.
-/

@[expose] public section
noncomputable section
namespace CatLib.BimoduleFunctor
open CategoryTheory MonoidalCategory MonoidalOpposite
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal Functor.OplaxLeftLinear
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
variable {C : Type*} [Category* C] [MonoidalCategory C]
local notation "R" => regularCenter C

theorem regular_delta (Z W : Center C) (X : C) :
    (δ R W Z).unmop.hom.app X = X ◁ (W.2.β Z.1).hom ≫ (α_ X Z.1 W.1).inv := by
  have e := congrArg (fun a => a.unmop.hom.app X) (μ_δ (regularCenter C) W Z)
  change (μ R W Z).unmop.hom.app X ≫ (δ R W Z).unmop.hom.app X = 𝟙 _ at e
  rw [regularCenter_tensorator,Category.assoc,← Iso.eq_inv_comp, Category.comp_id] at e
  change (whiskerLeftIso X (W.2.β Z.1)).inv ≫ _ = _ at e
  exact (Iso.inv_comp_eq _).mp e

theorem regular_braiding_app (Z W : Center C) (X : C) :
    ((μ R Z W ≫ (R).map (β_ Z W).hom ≫ δ R W Z).unmop.hom.app X) =
      (α_ X W.1 Z.1).hom ≫ X ◁ (W.2.β Z.1).hom ≫ (α_ X Z.1 W.1).inv := by
  change (μ R Z W).unmop.hom.app X ≫ ((R).map (β_ Z W).hom).unmop.hom.app X ≫
    (δ R W Z).unmop.hom.app X = _
  rw [regularCenter_tensorator,regularCenter_map,regular_delta]
  change ((α_ X W.1 Z.1).hom ≫ X ◁ (Z.2.β W.1).inv) ≫ X ◁ (Z.2.β W.1).hom ≫ _ = _
  rw [Category.assoc,← whiskerLeft_comp_assoc,Iso.inv_hom_id,whiskerLeft_id,Category.id_comp]

theorem regular_leftLineator (Z : Center C) (X Y : C) :
    δₗ ((R).obj Z).unmop.toFunctor X Y = (α_ X Y Z.1).hom := by
  apply (cancel_epi (Functor.LaxLeftLinear.μₗ ((R).obj Z).unmop.toFunctor X Y)).mp
  rw [Functor.LeftLinear.μₗ_comp_δₗ]
  exact (Iso.inv_hom_id _).symm

theorem regular_braiding (Z W : Center C) :
    Interchanges ((R).obj Z).unmop ((R).obj W).unmop
      (μ R Z W ≫ (R).map (β_ Z W).hom ≫ δ R W Z).unmop := by
  intro X Y
  rw [regular_braiding_app]
  unfold separate separate'
  rw [regularCenter_rightLineator, regularCenter_rightLineator, regular_leftLineator, regular_leftLineator]
  change ((α_ _ _ _).hom ≫ _ ≫ _) ≫
      (α_ X Y Z.1).hom ▷ W.1 ≫ (α_ X (Y ⊗ Z.1) W.1).hom ≫
        X ◁ (W.2.β (Y ⊗ Z.1)).inv ≫ (α_ X W.1 (Y ⊗ Z.1)).inv =
    ((α_ X Y W.1).hom ≫ X ◁ (W.2.β Y).inv ≫ (α_ X W.1 Y).inv) ▷ Z.1 ≫
      (α_ (X ⊗ W.1) Y Z.1).hom
  have v : W.2.β (Y ⊗ Z.1) =
      RelativeHalfBraiding.crossTests (W.2.β Y) (W.2.β Z.1) := Iso.ext (W.2.monoidal Y Z.1)
  rw [v]
  simp only [RelativeHalfBraiding.crossTests,Iso.trans_inv,Iso.symm_inv,whiskerRightIso_inv,
    whiskerLeftIso_inv,Category.assoc]
  simp only [whiskerLeft_comp,Category.assoc]
  rw [pentagon_assoc X Y Z.1 W.1,Iso.inv_hom_id_assoc,associator_naturality_right_assoc,
    ← whiskerLeft_comp_assoc, ← whiskerLeft_comp,Iso.hom_inv_id,whiskerLeft_id,whiskerLeft_id,Category.id_comp]
  monoidal

end CatLib.BimoduleFunctor
