/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 11:57:52 +08:00
-/
module

public import CatLib.FusionCategory.Grading.LiftedSection
public import CatLib.FusionCategory.Grading.LiftPassage

/-!
# Naturality in the chosen boundary identification

Postcomposing the identification of the induced action changes the
passages by whiskering with the same isomorphism.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardMultiplication.NeutralCharge.Positive
open CategoryTheory MonoidalCategory MonoidalOpposite PicardModule FusionCenter
open Functor.LaxMonoidal
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] Abelian.hasFiniteBiproducts MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4800
set_option synthInstance.maxSize 4096
universe u
variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G]
    {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]
    {P : PicardMultiplication k G C} {b : P.NeutralCharge}
    (hb : b.Positive)
    (nd : IsMugerNondegenerate C)
    {L D : Discrete G ⥤ BraidedAut k C}
    (i : L ≅ hb.action ⋙ (boundaryEquivalence k C nd).functor)
    (j : D ≅ hb.action ⋙ (boundaryEquivalence k C nd).functor)
    (η : L ≅ D)
local notation "S" g:max => picard b hb g
local notation "R" => reverseBraided (A := C)
local notation "A" K:max g:max => Functor.obj (BraidedAut.action K) (Discrete.mk g)
local notation "p" g:max => CategoryTheory.Functor.map (BraidedAut.forget k C) (η.hom.app (Discrete.mk g))

theorem sectionCharge_change (w : η ≪≫ j = i) (g : G) (X : C) (m : (S g).fusionBimodule.carrier) :
    ((hb.sectionCharge nd j g).iso X m).hom =
      ((hb.sectionCharge nd i g).iso X m).hom ≫ (p g).app X ⊵ₗ m := by
  let f := (p g).app X
  let T := (S g).centralTransport
  have e : T.map ((R).map f) ≫ (hb.sectionAt nd j g).hom.app X =
      (hb.sectionAt nd i g).hom.app X := by
    let t := ((BraidedAut.forget k C).map (j.hom.app (Discrete.mk g))).app X
    let d := (negativeSection nd).iso (S g)
    subst i
    change T.map ((R).map f) ≫ T.map ((R).map t) ≫ d.hom.app X =
      T.map ((R).map (((BraidedAut.forget k C).map
        (η.hom.app (Discrete.mk g) ≫ j.hom.app (Discrete.mk g))).app X)) ≫ d.hom.app X
    rw [← T.map_comp_assoc,← (R).map_comp,(BraidedAut.forget k C).map_comp,NatTrans.comp_app]
  apply (cancel_mono ((hb.sectionCharge nd j g).iso X m).inv).mp
  rw [Iso.hom_inv_id,Category.assoc]
  apply (cancel_epi ((hb.sectionCharge nd i g).iso X m).inv).mp
  rw [Category.comp_id,Iso.inv_hom_id_assoc]
  change ((S g).boundaryCrossing (hb.sectionAt nd i g) X m).hom =
    f ⊵ₗ m ≫ ((S g).boundaryCrossing (hb.sectionAt nd j g) X m).hom
  have v : f ⊵ₗ m ≫ ((S g).translation.iso ((R).obj ((A D g).obj X)) m).hom =
      ((S g).translation.iso ((R).obj ((A L g).obj X)) m).hom ≫
        m ⊴ᵣ (T.map ((R).map f)).f :=
    (S g).translation.naturality_center ((R).map f) m
  erw [boundaryCrossing_hom,boundaryCrossing_hom,reassoc_of% v,
    ← MonoidalRightAction.actionHomRight_comp,← Center.comp_f,e]
  rfl

variable [L.Monoidal] [D.Monoidal] {a : P.Reassociation}
    {ha : P.CompatibleReassociation a} (hi : hb.CompatibleAction nd i ha)
    (hj : hb.CompatibleAction nd j ha)
open CompatibleReassociation

theorem pass_change (w : η ≪≫ j = i) (r : P.CoherentReassociation) (m : r.pieces) (X : C) :
    (r.pass (hb.sectionTwist nd j ha hj) m X).hom =
      (r.pass (hb.sectionTwist nd i ha hi) m X).hom ≫ r.marking.map ((p m.degree).app X) ▷ m := by
  let t := hb.sectionTwist nd i ha hi
  let t' := hb.sectionTwist nd j ha hj
  have v : (inside t' r.property.1 r.identityCorrection m X).hom =
      (inside t r.property.1 r.identityCorrection m X).hom ≫
        P.leftActMap ((p m.degree).app X) m := by
    exact (congrArg (P.tag m.degree).map (hb.sectionCharge_change nd i j η w m.degree X m.obj)).trans
      (Functor.map_comp _ _ _)
  apply (cancel_epi ((r.half b X).β m).hom).mp
  apply (cancel_epi (r.left X m).hom).mp
  erw [r.left_pass,r.left_pass_assoc,v,Category.assoc,r.left_natural]

end CatLib.PicardMultiplication.NeutralCharge.Positive
