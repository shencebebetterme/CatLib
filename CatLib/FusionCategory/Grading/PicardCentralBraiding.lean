/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:05:06 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PicardCentralFunctor
public import CatLib.TensorCategory.Module.CenterBraidingCriterion

/-! # Braided central translation of the neutral sector

The middle balancing computes the interchange of two translations.
Thus their central lift preserves the prescribed positive braiding.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardMultiplication.CompatibleReassociation
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open Functor.OplaxLeftLinear Functor.LaxLeftLinear
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000
universe u
variable {k G : Type u} [Field k] [Group G] [IsAlgClosed k]
    {C : Type (u+1)} [Category.{u} C] [FusionCategory k C] [BraidedCategory C]
    {P : PicardMultiplication k G C} {a : P.Reassociation}
    (h : P.CompatibleReassociation a) (j : (P.homogeneousGrading a).Correction) (b : P.NeutralCharge)
local notation "K" => corrected h j
local notation "A" => actionFunctor h j b
local notation "L" X:max => centralTranslation h j b X

theorem action_braiding_app (X Y : C) (g : G) (m : (P.piece g).carrier) :
    (μ A X Y ≫ (A).map (β_ X Y).hom ≫ δ A Y X).unmop.hom.app ((P.tag g).obj m) =
      (P.tag g).map (centralActionIso ((Center.ofBraided C).obj X) Y m).hom := by
  have e : δ A Y X = (h.actionProduct j b Y X).inv := by
    apply (cancel_epi (μ A Y X)).mp
    rw [μ_δ]
    exact (h.actionProduct j b Y X).hom_inv_id.symm
  rw [e]
  simp only [centralActionIso,Iso.trans_hom,Functor.map_comp]
  rfl

omit [BraidedCategory C] in
theorem action_left (X : C) (g l : G) (x : (P.piece g).carrier) (y : (P.piece l).carrier) :
    δₗ (L X).toFunctor (show K from (P.tag g).obj x) (show K from (P.tag l).obj y) =
      (P.tag (g*l)).map ((P.product g l).outer.carry y (b.iso g X x).hom) := by
  rw [← h.middle_tag j b X]
  apply (cancel_epi (μₗ (L X).toFunctor (show K from (P.tag g).obj x) (show K from (P.tag l).obj y))).mp
  rw [Functor.LeftLinear.μₗ_comp_δₗ]
  exact (Iso.inv_hom_id _).symm

omit [BraidedCategory C] in
theorem action_right (X : C) (g l : G) (x : (P.piece g).carrier) (y : (P.piece l).carrier) :
    δₗ (L X).toFunctor (mop (show K from (P.tag l).obj y)) (show K from (P.tag g).obj x) =
      (P.tag (g*l)).map ((P.product g l).outer.leftIso X x y).hom := by
  apply (cancel_epi (μₗ (L X).toFunctor (mop (show K from (P.tag l).obj y)) (show K from (P.tag g).obj x))).mp
  rw [Functor.LeftLinear.μₗ_comp_δₗ]
  exact (Iso.inv_hom_id _).symm

theorem action_braiding (hb : b.Positive) :
    BimoduleFunctor.InterchangesBraiding (A) := by
  rintro X Y ⟨g,x⟩ ⟨l,y⟩
  unfold BimoduleFunctor.separate BimoduleFunctor.separate'
  let T := (P.product g l).tensor.obj
  erw [h.action_braiding_app j b X Y (g*l) (T.toFunctor.obj (x,y)),
    h.action_left j b X g l x y,h.action_right j b Y g l x (X ⊙ₗ y),
    h.action_right j b Y g l x y,h.action_left j b X g l (Y ⊙ₗ x) y]
  have e := congrArg (P.tag (g*l)).map ((P.product g l).outer.carry_interchange
    ((Center.ofBraided C).obj X) Y x y _ _ (hb g X Y x))
  simp only [Functor.map_comp] at e
  exact e

/-- The central functor associated to a positive comparison is braided. -/
@[implicit_reducible] def centerBraided (hb : b.Positive) : (h.centerFunctor j b).Braided :=
  BimoduleFunctor.inverseBraided (A) (h.action_braiding j b hb)

end CatLib.PicardMultiplication.CompatibleReassociation
