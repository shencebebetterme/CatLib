/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:15:54 +08:00
-/
module

public import CatLib.FusionCategory.Grading.ChargedMarking
public import CatLib.FusionCategory.Grading.PicardCentralBraiding
public import CatLib.TensorCategory.Module.CentralPlacement

/-! # Comparing the two realizations of a central marking

Evaluating the central translation at the tensor unit gives the same
marking as the one from the balanced products. The isomorphism transports
all crossings, on all test objects.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardMultiplication.CoherentReassociation
open CategoryTheory MonoidalCategory MonoidalOpposite BimoduleFunctor
open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal Functor.OplaxLeftLinear
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1500000
set_option maxRecDepth 4800
set_option synthInstance.maxSize 4096
universe u
variable {k G : Type u} [Field k] [Group G] [IsAlgClosed k]
    {C : Type (u+1)} [Category.{u} C] [FusionCategory k C]
    {P : PicardMultiplication k G C} (a : P.CoherentReassociation) (b : P.NeutralCharge)

def central : C ⥤ Center a.pieces := a.property.1.centerFunctor a.identityCorrection b

local notation "K" => a.pieces
local notation "U" => 𝟙_ (K)
local notation "J" => a.marking
local notation "Z" => central a b
local notation "F" => (Z) ⋙ Center.forget (K)
def centralAction : C ⥤ (BimoduleFunctor a.pieces a.pieces a.pieces a.pieces)ᴹᵒᵖ := a.property.1.actionFunctor a.identityCorrection b
local notation "T" => centralAction a b
def placing : (T) ≅ (Z) ⋙ regularCenter a.pieces := regularComparison (T)
local notation "E" => placing a b
def exchange (X : C) : a.L X ≅ a.R X := b.interchange X

instance : (Z).Monoidal := by unfold central; infer_instance
instance : (T).Monoidal := by unfold centralAction; infer_instance
instance : (E).hom.IsMonoidal :=
  inferInstanceAs (regularComparison (T)).hom.IsMonoidal

/-- Compare the two choices of representative object at the unit. -/
def placement (X : C) : ((Z).obj X).1 ≅ (J).obj X :=
  (ρ_ (((Z).obj X).1)).symm ≪≫ (placeLeft E X (U)).symm ≪≫ a.unitMark X

@[reassoc] theorem placement_left (X : C) (m : K) :
    (placeLeft E X m).hom ≫ (a.placement b X).hom ▷ m = (a.left X m).hom := by
  have n : (a.L X).map (λ_ m).inv ≫ (placeLeft E X ((U) ⊗ m)).hom =
      (placeLeft E X m).hom ≫ ((Z).obj X).1 ◁ (λ_ m).inv :=
    placeLeft_naturality E X (λ_ m).inv
  have p : (a.unitMove X).l (U) m ≫ (placeLeft E X (U)).hom ▷ m ≫
      (α_ (((Z).obj X).1) (U) m).hom = (placeLeft E X ((U) ⊗ m)).hom := by
    rw [← placeLeft_pair]
    have d := a.property.1.action_right a.identityCorrection b X (𝟙_ K).degree m.degree
      (𝟙_ K).obj m.obj
    exact congrArg (· ≫ _) d.symm
  change _ ≫ ((ρ_ _).inv ≫ (placeLeft E X (U)).inv ≫ (a.unitMark X).hom) ▷ m =
    (a.L X).map (λ_ m).inv ≫ (a.unitMove X).l (U) m ≫ (a.unitMark X).hom ▷ m
  rw [comp_whiskerRight,comp_whiskerRight,← triangle_assoc_comp_left_inv,Category.assoc,
    ← reassoc_of% n,← p,Category.assoc,Category.assoc,
    Iso.hom_inv_id_assoc,hom_inv_whiskerRight_assoc]

@[reassoc] theorem placement_right (X : C) (m : K) :
    (placeRight E X m).hom ≫ m ◁ (a.placement b X).hom =
      (a.exchange b X).hom.app m ≫ (a.right m X).hom := by
  let d := a.unitMove X
  have p : d.l m (U) ≫ (placeRight E X m).hom ▷ (U) ≫
        (α_ m (((Z).obj X).1) (U)).hom =
      d.l m (U) ≫ (a.exchange b X).hom.app m ▷ (U) ≫ d.b m (U) ≫
        m ◁ (placeLeft E X (U)).hom := by
    have r : δₗ ((T).obj X).unmop.toFunctor (mop (U)) m = d.l m (U) :=
      a.property.1.action_right a.identityCorrection b X m.degree (𝟙_ K).degree m.obj (𝟙_ K).obj
    have l : δₗ ((T).obj X).unmop.toFunctor m (U) =
        d.l m (U) ≫ (a.exchange b X).hom.app m ▷ (U) ≫ d.b m (U) := by
      have q := a.property.1.action_left a.identityCorrection b X m.degree (𝟙_ K).degree
        m.obj (𝟙_ K).obj
      rw [← a.property.1.middle_tag a.identityCorrection b X] at q
      exact q
    have q := placeRight_middle E X m (U)
    rw [r,l,Category.assoc,Category.assoc] at q
    exact q
  have z := (cancel_epi (d.l m (U))).mp p
  let : (tensorRight (U)).Faithful := Functor.Faithful.of_iso (rightUnitorNatIso _).symm
  apply (tensorRight (U)).map_injective
  apply (cancel_mono (α_ m ((J).obj X) (U)).hom).mp
  change (_ ≫ _) ▷ (U) ≫ _ = (_ ≫ _) ▷ (U) ≫ _
  rw [comp_whiskerRight,comp_whiskerRight,Category.assoc,Category.assoc,
    associator_naturality_middle,reassoc_of% z,← whiskerLeft_comp,
    a.placement_left,← d.balance_tensor (a.unitMark X)]

theorem placement_crossing (X : C) (m : K) :
    (((Z).obj X).2.β m).hom ≫ m ◁ (a.placement b X).hom =
      (a.placement b X).hom ▷ m ≫ ((a.half b X).β m).hom := by
  apply (cancel_epi (placeLeft E X m).hom).mp
  rw [placeLeft_beta_assoc E X m,a.placement_right,a.placement_left_assoc,a.left_half]
  rfl

end CatLib.PicardMultiplication.CoherentReassociation
