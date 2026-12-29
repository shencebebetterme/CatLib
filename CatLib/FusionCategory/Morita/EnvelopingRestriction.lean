/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 11:48:03 +08:00
-/
module

public import CatLib.FusionCategory.Morita.EnvelopingCenter
public import CatLib.CategoryTheory.Monoidal.PairPresentationCrossing

/-! # Restriction from the enveloping action to the two factors

The four crossings and the two lineators are calculated before passing
to the Drinfeld center of bimodule endofunctors.
-/

@[expose] public section
noncomputable section
namespace CatLib.EnvelopingAction
open CategoryTheory Category MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open Functor.LaxLeftLinear Functor.LeftLinear Functor.LaxMonoidal Functor.OplaxMonoidal
open RelativeHalfBraiding TensorCategory DualModuleCategory
open scoped CategoryTheory.Prod MonoidalLeftAction MonoidalRightAction
attribute [local instance] endofunctorMonoidalCategory monoidalOppositeLeftAction
  MultifusionCategory.reverseTensor
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1050000
set_option maxRecDepth 4800
set_option synthInstance.maxSize 4096
universe v u
variable {k : Type*} [Field k] {C D : Type*} {E : Type u}
    [Category.{v} C] [Category.{v} D] [Category.{v} E]
    [MultifusionCategory k C] [MultifusionCategory k D] [MultifusionCategory k E]
    (T : DeligneTensorProduct.{v,u} k C Dᴹᵒᵖ E) [T.tensor.obj.Monoidal]

variable {P : Type u} [Category.{v} P] [Abelian P] [Linear k P]
    [MonoidalLeftAction E P] [LinearModuleCategory E P k]
    [MonoidalLeftAction C P] [MonoidalRightAction D P] [BimoduleCategory C D P]
    (q : PairInterchange.Presentation (BimoduleCategory.pairInterchange C D P)
      (T.tensor.obj ⋙ curriedActionMop E P))
local instance exactLeft (X : E) : PreservesFiniteColimits (actionLeft P X) :=
  (actionLeft_exact X).2
local notation "J" => T.tensor.obj
local notation "K" => T.dualToBimodule q
local notation "U" => curriedActionMop E P
local notation "A" => J ⋙ (U)
local notation "Z₀" => Center C × Center Dᴹᵒᵖ
local notation "F" => T.centerExterior ⋙ centerAction E P k

omit [MonoidalLeftAction C P] [MonoidalRightAction D P] [BimoduleCategory C D P] in
/-- The restricted half-braiding of an exterior translation is the image
of the componentwise crossing by the joint action. -/
theorem exterior_crossing (Z : Z₀) (X : C × Dᴹᵒᵖ) :
    (((T.restrictDual P).obj ((F).obj Z).1).2.β X).hom =
      (mapCrossing (A) ((Z.1.2.β X.1).prod (Z.2.2.β X.2))).hom := by
  change (mapCrossing (U) ((T.centerExterior.obj Z).2.β ((J).obj X))).hom = _
  rw [mapCrossing_hom, T.centerExterior_crossing]
  simp only [mapCrossing_hom, Functor.comp_map, comp_μ, comp_δ, Functor.map_comp, assoc]
  rfl

omit [LinearModuleCategory E P k] in
/-- Restricting a functor to a bimodule does not change the components
of its monoidal tensor comparison. -/
theorem tensor (X Y : DualModuleCategory E P k) (m : P) :
    (μ (K) X Y).unmop.hom.app m = 𝟙 _ := by
  change 𝟙 _ ≫ (𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _ = _
  simp only [id_comp]
  rfl

omit [LinearModuleCategory E P k] in
theorem left_lineator (V : DualModuleCategory E P k) (X : C) (m : P) :
    (q.leftIso.hom.app X).unmop.app (V.unmop.obj.toFunctor.obj m) ≫
      μₗ V.unmop.obj.toFunctor ((J).obj (X,𝟙_ Dᴹᵒᵖ)) m =
    μₗ ((K).obj V).unmop.toFunctor X m ≫
      V.unmop.obj.toFunctor.map ((q.leftIso.hom.app X).unmop.app m) := by
  let b := ((T.restrictDual P).obj V).2
  have t := CrossingSquare.symm (e := (q.leftIso.app X).symm) (q.left_square b X)
  exact congrArg (fun f => f.unmop.app m) (t.inv_comm)

omit [LinearModuleCategory E P k] in
theorem right_lineator (V : DualModuleCategory E P k) (Y : Dᴹᵒᵖ) (m : P) :
    (q.rightIso.hom.app Y).unmop.app (V.unmop.obj.toFunctor.obj m) ≫
      μₗ V.unmop.obj.toFunctor ((J).obj (𝟙_ C,Y)) m =
    μₗ ((K).obj V).unmop.toFunctor Y m ≫
      V.unmop.obj.toFunctor.map ((q.rightIso.hom.app Y).unmop.app m) := by
  let b := ((T.restrictDual P).obj V).2
  have t := CrossingSquare.symm (e := (q.rightIso.app Y).symm) (q.right_square b Y)
  exact congrArg (fun f => f.unmop.app m) (t.inv_comm)

end CatLib.EnvelopingAction
