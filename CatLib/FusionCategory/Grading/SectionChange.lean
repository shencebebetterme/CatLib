/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 11:53:52 +08:00
-/
module

public import CatLib.FusionCategory.Grading.SectionArrows
public import CatLib.FusionCategory.Grading.MarkedPassage
public import CatLib.FusionCategory.Grading.ChargePresentation
public import CatLib.CategoryTheory.Monoidal.ReflectTransformation

/-!
# Changing a positive presentation with specified boundary action

The left module equivalence underlying a positive change is the lift of
that change through the inclusion into the Brauer–Picard groupoid. Its
action on the center can be computed directly from that lift.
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
    {P Q : PicardMultiplication k G C} {b : P.NeutralCharge} {c : Q.NeutralCharge}
    (hb : b.Positive) (hc : c.Positive)
local notation "S" g:max => picard b hb g
local notation "R" g:max => picard c hc g
local notation "F₀" => toBrauerPicard k C

variable (g : G) (K : BrauerPicard.Change (P.component g) (Q.component g))

/-- The original bimodule change viewed only on the left modules. -/
def onLeft : ModuleEquivalence C (S g).carrier (R g).carrier :=
  { toModuleFunctor := K.functor.toModuleFunctor
    isEquivalence := K.toEquivalence.isEquivalence_functor }

variable (f : picard b hb g ⟶ picard c hc g)
    (w : BrauerPicard.ofEquivalence K ≫ (hc.presentation g).identify =
      (hb.presentation g).identify ≫ (toBrauerPicard k C).map f)

theorem iso_of_lift (e : ModuleEquivalence C (S g).carrier (R g).carrier)
    (h : BrauerPicard.ofEquivalence K ≫ (hc.presentation g).identify =
      (hb.presentation g).identify ≫ (F₀).map (ofEquivalence e)) :
    Nonempty ((K.trans (hc.equivalence g)).functor ≅
      ((hb.equivalence g).trans ((S g).bimoduleEquivalence (R g) e)).functor) :=
  (BrauerPicard.ofEquivalence_eq_iff (M := P.component g) (N := (R g).positiveBimodule)
    (K.trans (hc.equivalence g))
    ((hb.equivalence g).trans ((S g).bimoduleEquivalence (R g) e))).mp h

include w in
theorem onLeft_eq : ofEquivalence (hb.onLeft hc g K) = f := by
  obtain ⟨e,rfl⟩ := ofEquivalence_surjective f
  obtain ⟨d⟩ := hb.iso_of_lift hc g K e w
  refine (ofEquivalence_eq_iff _ _).mpr ⟨(ModuleFunctor.compId _).symm ≪≫ ?_ ≪≫
    ModuleFunctor.idComp _⟩
  exact ModuleFunctor.isoMk (BimoduleFunctor.forget.mapIso d) d.hom.left d.inv.left

attribute [local instance] positiveDual

include w in
theorem changeIso_eq [(P.piece g).rightActionDual.IsEquivalence]
    [(Q.piece g).rightActionDual.IsEquivalence] :
    (hb.comparison g).changeIso (hc.comparison g) K =
      (transportFunctor.{u,u+1} k C).mapIso (asIso f) := by
  obtain ⟨e,rfl⟩ := ofEquivalence_surjective f
  obtain ⟨d⟩ := hb.iso_of_lift hc g K e w
  have a := (hb.comparison g).changeIso_of_iso (R g).translation _ _ d
  rw [(hb.comparison g).changeIso_trans (hc.comparison g) (R g).translation,
    hc.changeIso,Iso.trans_refl,hb.changeIso_lift] at a
  exact a

variable (nd : IsMugerNondegenerate C) {a : P.Reassociation} {d : Q.Reassociation}
    (ha : P.CompatibleReassociation a) (hd : Q.CompatibleReassociation d)
    {D : Discrete G ⥤ BraidedAut k C} [D.Monoidal]
    (i : D ≅ hb.action ⋙ (boundaryEquivalence k C nd).functor)
    (j : D ≅ hc.action ⋙ (boundaryEquivalence k C nd).functor)
    (hi : hb.CompatibleAction nd i ha) (hj : hc.CompatibleAction nd j hd)
local notation "E" => CategoryTheory.Equivalence.functor (boundaryEquivalence k C nd)

theorem exists_section_change :
    ∃ r : P.ProductIso Q, r.PreservesCharge b c ∧
      r.PreservesTwist (hb.sectionTwist nd i ha hi) (hc.sectionTwist nd j hd hj) := by
  let := monoidal k C nd
  let := boundaryMonoidal k C nd
  let := hb.actionMonoidal nd ha
  let := hc.actionMonoidal nd hd
  let : i.hom.IsMonoidal := hi
  let : j.hom.IsMonoidal := hj
  let : (i.symm ≪≫ j).hom.IsMonoidal := inferInstanceAs (i.inv ≫ j.hom).IsMonoidal
  obtain ⟨u,⟨hu,w⟩,_⟩ :=
    existsUnique_monoidalIso_of_whiskerRight (E) (F := hb.action) (G := hc.action) (i.symm ≪≫ j)
  let f (g : G) : (S g) ⟶ (R g) := u.hom.app (Discrete.mk g)
  choose L hL using fun g : G => BrauerPicard.ofEquivalence_surjective
    ((hb.presentation g).identify ≫ (F₀).map (f g) ≫ inv (hc.presentation g).identify)
  have W (g : G) : BrauerPicard.ofEquivalence (L g) ≫ (hc.presentation g).identify =
      (hb.presentation g).identify ≫ (F₀).map (f g) := by
    rw [hL,Category.assoc,Category.assoc,IsIso.inv_hom_id,Category.comp_id]
  let (x : G) := (P.hasInverse x).rightActionDual_isEquivalence
  let (x : G) := (Q.hasInverse x).rightActionDual_isEquivalence
  let (x : G) := (P.piece x).functor_linear (Q.piece x) (L x).functor
  have q (g : G) : (hb.comparison g).changeIso (hc.comparison g) (L g) =
      (transportFunctor.{u,u+1} k C).mapIso (asIso (u.hom.app (Discrete.mk g))) :=
    hb.changeIso_eq hc g (L g) (f g) (W g)
  have p (g h : G) : (P.product g h).IsProductMap (Q.product g h) (L g) (L h) (L (g*h)) := by
    refine ((hb.realizes g h nd).change_iff (hc.realizes g h nd) (Q.hasInverse (g*h))
      ((hb.comparison g).changeIso (hc.comparison g) (L g))
      ((hb.comparison h).changeIso (hc.comparison h) (L h))
      ((hb.comparison (g*h)).changeIso (hc.comparison (g*h)) (L (g*h))) (L g) (L h) (L (g*h))
      ((hb.comparison g).changeIso_preservedBy (hc.comparison g) (L g))
      ((hb.comparison h).changeIso_preservedBy (hc.comparison h) (L h))
      ((hb.comparison (g*h)).changeIso_preservedBy (hc.comparison (g*h)) (L (g*h)))).mpr ?_
    rw [q,q,q]
    exact (coherentTransport.{u,u+1} nd).mul_natural_of_square
      (μ hb.action (Discrete.mk g) (Discrete.mk h))
      (μ hc.action (Discrete.mk g) (Discrete.mk h))
      _ _ _ (hu.tensor (Discrete.mk g) (Discrete.mk h))
  refine ⟨ProductIso.ofEquivalent L p,(ProductIso.preservesCharge_iff_lifts hb hc _).mpr
    (fun g => ⟨f g,W g⟩),?_⟩
  intro g
  apply (hb.sectionCharge_iff hc nd i j g (hb.onLeft hc g (L g))).mpr
  rw [hb.onLeft_eq hc g (L g) (f g) (W g)]
  have l : (E).map (f g) = i.inv.app (Discrete.mk g) ≫ j.hom.app (Discrete.mk g) :=
    NatTrans.congr_app w _
  rw [l,Iso.hom_inv_id_app_assoc]

end CatLib.PicardMultiplication.NeutralCharge.Positive
