/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 14:50:01 +08:00
-/
module

public import CatLib.TensorCategory.Center.RegularSectionLineators
public import CatLib.TensorCategory.Module.DualCenterBraiding
public import CatLib.CategoryTheory.Monoidal.CenterPseudofunctor

/-! # The Morita center comparison on regular bimodule endofunctors

Transport EGNO's center action of the enveloping category through the
equivalence with regular bimodule endofunctors. A central translation
crosses a bimodule functor by the composite of its two lineators.
-/

@[expose] public section
noncomputable section
namespace CatLib.InternalHochschild.RegularEnvelopingAction
open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open Functor.LaxLeftLinear Functor.LeftLinear Functor.Monoidal
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod MonoidalLeftAction
open SandwichLineator FusionCenter
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
  FiniteMultitensorCategory.reverseTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v
variable {k : Type*} [Field k]
    {C : Type u} [Category.{v} C] [FiniteMultitensorCategory k C]
    {E : Type u} [Category.{v} E] [FiniteMultitensorCategory k E] [MonoidalLeftAction E C]
    (T : DeligneTensorProduct.{v,u} k C Cᴹᵒᵖ E) [T.tensor.obj.Monoidal]
    (r : RegularEnvelopingAction T.tensor.obj) [LinearModuleCategory E C k]

local notation "J" => T.tensor.obj
local notation "B" => BimoduleFunctor C C C C
local notation "D" => DualModuleCategory E C k
local notation "V" => Equivalence.functor (dualBimoduleEquivalence T r)
local notation "ZC" => Center C × Center Cᴹᵒᵖ
local instance action_preserves (X : E) :
    PreservesFiniteColimits (actionLeft C X) := (actionLeft_exact X).2

/-- The center comparison to the center of regular bimodule endofunctors. -/
abbrev moritaCenter : Center E ⥤ Center (Bᴹᵒᵖ) :=
  DualModuleCategory.centerAction E C k ⋙ mapEquivalence (V)

/-- The action of an exterior central pair, with its two levels of crossings. -/
abbrev centerTranslation : ZC ⥤ Center (Bᴹᵒᵖ) := T.centerExterior ⋙ moritaCenter T r

local notation "H" => centerTranslation T r

/-- The tensorator of the two-sided restriction acts by the identity. -/
theorem restriction_tensorator (X Y : D) (m : C) :
    (μ (V) X Y).unmop.hom.app m = 𝟙 _ := by
  change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
  simp

theorem restriction_cotensorator (X Y : D) (m : C) :
    (δ (V) X Y).unmop.hom.app m = 𝟙 _ := by
  change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
  simp

/-- On a restricted module functor the transported half-braiding acts by
the original lineator. -/
theorem moritaCenter_image (Z : Center E) (Y : D) (m : C) :
    (((moritaCenter T r).obj Z).2.β ((V).obj Y)).hom.unmop.hom.app m =
      μₗ Y.unmop.obj.toFunctor Z.1 m := by
  change (((mapEquivalence (V)).obj ((DualModuleCategory.centerAction E C k).obj Z)).2.β
    ((V).obj Y)).hom.unmop.hom.app m = _
  rw [mapEquivalence_crossing]
  let X := ((DualModuleCategory.centerAction E C k).obj Z).1
  change (μ (V) X Y).unmop.hom.app m ≫ μₗ Y.unmop.obj.toFunctor Z.1 m ≫
    (δ (V) Y X).unmop.hom.app m = _
  erw [restriction_tensorator, restriction_cotensorator, Category.id_comp, Category.comp_id]

/-- After identifying the action on a pure tensor, the crossing is the
simultaneous lineator of the bimodule functor. -/
theorem centerTranslation_crossing (P : ZC) (Y : B) (m : C) :
    (((H).obj P).2.β (mop Y)).hom.unmop.hom.app m ≫ Y.toFunctor.map (r.iso (underlying P) m).hom =
      (r.iso (underlying P) (Y.toFunctor.obj m)).hom ≫ ((ofBimodule Y).iso (underlying P) m).hom := by
  let U : D := mop (ofBimoduleObj T r Y)
  let e : (V).obj U ≅ mop Y := (recover T r Y).mop
  have nat := congrArg (fun f => f.unmop.hom.app m) (((H).obj P).2.naturality e.hom)
  change (J).obj (underlying P) ⊴ₗ 𝟙 (Y.toFunctor.obj m) ≫
    (((H).obj P).2.β (mop Y)).hom.unmop.hom.app m =
    (((moritaCenter T r).obj (T.centerExterior.obj P)).2.β ((V).obj U)).hom.unmop.hom.app m ≫ 𝟙 _ at nat
  rw [moritaCenter_image, actionHomRight_id, Category.id_comp, Category.comp_id] at nat
  rw [nat, ← ofBimoduleObj_lineator T r]
  exact r.restrict_comm (ofBimoduleObj T r Y).obj (underlying P) m

/-- For the first central embedding only the left lineator remains. -/
theorem centerTranslation_left (Z : Center C) (Y : B) (m : C) :
    (((H).obj (leftCenter Z)).2.β (mop Y)).hom.unmop.hom.app m ≫
      Y.toFunctor.map ((r.iso (lPair Z.1) m).hom ≫ (ρ_ _).hom) =
    (r.iso (lPair Z.1) (Y.toFunctor.obj m)).hom ≫ (ρ_ _).hom ≫ leftMap Y Z.1 m := by
  rw [Y.toFunctor.map_comp, ← ofBimodule_l]
  erw [reassoc_of% centerTranslation_crossing T r (leftCenter Z) Y m]
  exact congrArg ((r.iso _ _).hom ≫ ·) ((ofBimodule Y).adapt_comm (lPair Z.1) (lIso Z.1) m).symm

/-- For the second central embedding only the right lineator remains. -/
theorem centerTranslation_right (Z : Center C) (Y : B) (m : C) :
    (((H).obj (rightCenter Z)).2.β (mop Y)).hom.unmop.hom.app m ≫
      Y.toFunctor.map ((r.iso (rPair Z.1) m).hom ≫ ((λ_ m).hom ▷ Z.1)) =
    (r.iso (rPair Z.1) (Y.toFunctor.obj m)).hom ≫ (λ_ _).hom ▷ Z.1 ≫ rightMap Y Z.1 m := by
  rw [Y.toFunctor.map_comp, ← ofBimodule_r]
  erw [reassoc_of% centerTranslation_crossing T r (rightCenter Z) Y m]
  exact congrArg ((r.iso _ _).hom ≫ ·) ((ofBimodule Y).adapt_comm (rPair Z.1) (rIso Z.1) m).symm

end CatLib.InternalHochschild.RegularEnvelopingAction
