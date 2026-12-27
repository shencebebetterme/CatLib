/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:05:17 +08:00
-/
module

public import CatLib.FusionCategory.Grading.MarkedTag
public import CatLib.FusionCategory.Grading.CentralMarking
public import CatLib.FusionCategory.Grading.ChargedMarking

/-!
# Centrality detected on each homogeneous inclusion

Conjugating a crossing by the two translation isomorphisms identifies
its naturality, tensor and braided equations with their module-action forms.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardMultiplication.CoherentReassociation
open CategoryTheory MonoidalCategory MonoidalOpposite RelativeHalfBraiding
open Functor.LaxMonoidal Functor.LaxLeftLinear
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4800
set_option synthInstance.maxSize 4096
universe u
variable {k G : Type u} [Field k] [Group G] [IsAlgClosed k]
    {B : Type (u+1)} [Category.{u} B] [FusionCategory k B]
    {P : PicardMultiplication k G B} (a : P.CoherentReassociation)
local notation "H" => a.pieces
local notation "J" => a.marking
variable (b : ∀ T : B, HalfBraiding (C := a.pieces) (a.marking.obj T)) (g : G)
local notation "F" => inclusion a g
local notation "x" m:max => Functor.obj (F) m
local notation "l" T:max m:max => Iso.inv (left a T (x m))
local notation "r" T:max m:max => Iso.inv (right a (x m) T)
local notation "β₀" T:max m:max => Iso.hom (HalfBraiding.β (b T) (x m))

def unmark (T : B) (m : (P.piece g).carrier) : T ⊙ₗ m ≅ m ⊙ᵣ T :=
  (P.tag g).preimageIso (a.left T ((a.inclusion g).obj m) ≪≫ (b T).β ((a.inclusion g).obj m) ≪≫ (a.right ((a.inclusion g).obj m) T).symm)

local notation "s" T:max m:max => Iso.hom (unmark a b g T m)

@[reassoc] theorem unmark_spec (T : B) (m : (P.piece g).carrier) :
    l T m ≫ (F).map (s T m) = β₀ T m ≫ r T m := by
  change _ ≫ (P.tag g).map ((P.tag g).preimage _) = _
  rw [Functor.map_preimage,Iso.trans_hom,Iso.inv_hom_id_assoc]
  rfl

@[simp] theorem unmark_half (t : P.NeutralCharge) (T : B) (m : (P.piece g).carrier) :
    a.unmark (a.half t) g T m = t.iso g T m := by
  apply Iso.ext
  apply (P.tag g).map_injective
  apply (cancel_epi (a.left T (x m)).inv).mp
  rw [a.unmark_spec]
  change ((a.left T (x m)).inv ≫ _ ≫ (a.right (x m) T).hom) ≫ _ = _
  rw [Category.assoc,Category.assoc,Iso.hom_inv_id,Category.comp_id]
  rfl

theorem unmark_natural (T : B) {m n : (P.piece g).carrier} (f : m ⟶ n) :
    T ⊴ₗ f ≫ s T n = s T m ≫ f ⊵ᵣ T := by
  apply (P.tag g).map_injective
  apply (cancel_epi (a.left T (x m)).inv).mp
  rw [Functor.map_comp,Functor.map_comp,a.tag_left_map_assoc,a.unmark_spec,a.unmark_spec_assoc,
    a.tag_right_map,(b T).naturality_assoc]

theorem unmark_charge_iff {T S : B} (f : T ⟶ S) (m : (P.piece g).carrier) :
    f ⊵ₗ m ≫ s S m = s T m ≫ m ⊴ᵣ f ↔
    (J).map f ▷ x m ≫ β₀ S m = β₀ T m ≫ x m ◁ (J).map f := by
  rw [← (P.tag g).map_injective.eq_iff,Functor.map_comp,Functor.map_comp,
    ← cancel_epi (l T m),← a.tag_act_assoc,a.unmark_spec,a.unmark_spec_assoc,
    ← a.tag_right_natural,← Category.assoc,← Category.assoc,cancel_mono]

theorem unmark_tensor_iff (T S : B) (m : (P.piece g).carrier) :
    s (T ⊗ S) m ≫ (αₗ (mop S) (mop T) m).hom =
      (αₗ T S m).hom ≫ T ⊴ₗ (s S m) ≫
        μₗ (MonoidalRightAction.actionRight (P.piece g).carrier S) T m ≫ s T m ⊵ᵣ S ↔
    μ (J) T S ▷ x m ≫ β₀ (T ⊗ S) m =
      (crossProduct ((b T).β (x m)) ((b S).β (x m))).hom ≫ x m ◁ μ (J) T S := by
  rw [← Iso.eq_comp_inv,Category.assoc,← Iso.inv_comp_eq,
    ← (P.tag g).map_injective.eq_iff]
  simp only [Category.assoc,Functor.map_comp]
  rw [← cancel_epi (l T (S ⊙ₗ m)),← cancel_epi ((J).obj T ◁ l S m),
    a.tag_left_assoc_assoc,a.unmark_spec,a.tag_left_map_assoc,
    ← whiskerLeft_comp_assoc,a.unmark_spec,whiskerLeft_comp,Category.assoc,
    ← reassoc_of% a.tag_commute,a.tag_right_map_assoc,
    ← comp_whiskerRight_assoc,a.unmark_spec,comp_whiskerRight,Category.assoc,
    ← a.tag_right_assoc,Category.assoc]
  simp only [crossProduct,Iso.trans_hom,Iso.symm_hom,whiskerLeftIso_hom,whiskerRightIso_hom]
  rw [← cancel_epi (α_ ((J).obj T) ((J).obj S) (x m)).inv,
    ← cancel_mono (r (T ⊗ S) m)]
  simp only [Category.assoc,Iso.inv_hom_id_assoc]

theorem unmark_braided_test [BraidedCategory B] (T S : B) (m : (P.piece g).carrier) :
    s T (S ⊙ₗ m) =
      (centralActionIso ((Center.ofBraided B).obj T) S m).hom ≫
        S ⊴ₗ (s T m) ≫ μₗ (MonoidalRightAction.actionRight (P.piece g).carrier T) S m ↔
    (μ (J) T S ≫ (J).map (β_ T S).hom) ▷ x m =
      (((b T).β ((J).obj S)).hom ≫ μ (J) S T) ▷ x m := by
  rw [← (P.tag g).map_injective.eq_iff,Functor.map_comp,Functor.map_comp,
    ← cancel_epi (l T (S ⊙ₗ m)),← cancel_epi ((J).obj T ◁ l S m),
    a.unmark_spec]
  erw [(b T).naturality_assoc (l S m),(b T).monoidal]
  simp only [Category.assoc]
  rw [a.tag_commute,← whiskerLeft_comp_assoc,← a.unmark_spec,whiskerLeft_comp,
    Category.assoc,← a.tag_left_map_assoc]
  have z : (centralActionIso ((Center.ofBraided B).obj T) S m).hom ≫ (αₗ S T m).inv =
      (αₗ T S m).inv ≫ (β_ T S).hom ⊵ₗ m := by
    change ((αₗ T S m).inv ≫ (β_ T S).hom ⊵ₗ m ≫ (αₗ S T m).hom) ≫ _ = _
    rw [Category.assoc,Category.assoc,Iso.hom_inv_id,Category.comp_id]
  simp only [← Category.assoc]
  rw [cancel_mono,cancel_mono,← cancel_mono ((F).map (αₗ S T m).inv)]
  simp only [Category.assoc]
  erw [← Functor.map_comp,z,Functor.map_comp,a.tag_left_assoc g S T m,a.tag_left_assoc_assoc g T S m,
    ← a.tag_act g,Iso.hom_inv_id_assoc,← comp_whiskerRight_assoc,← comp_whiskerRight_assoc,
    cancel_epi,cancel_mono,eq_comm]


end CatLib.PicardMultiplication.CoherentReassociation
