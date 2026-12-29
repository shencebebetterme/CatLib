/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 11:52:32 +08:00
-/
module

public import CatLib.FusionCategory.Grading.SectionArrows
public import CatLib.FusionCategory.Grading.LiftedAssociators

/-!
# Rigidity of component maps at a fixed lift

For the charge induced by the negative section the boundary is faithful.
The twisted charge forces every change of fixed products to be trivial
as a left module functor. The original charge gives right linearity.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardMultiplication.NeutralCharge.Positive
open CategoryTheory MonoidalCategory MonoidalOpposite PicardModule FusionCenter
open Functor.LaxLeftLinear CoherentReassociation
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] Abelian.hasFiniteBiproducts MonoidalLeftAction.monoidalOppositeLeftAction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4800
set_option synthInstance.maxSize 4096
universe u

variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G]
    {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]
    {P : PicardMultiplication k G C} {b : P.NeutralCharge} (hb : b.Positive)
    (nd : IsMugerNondegenerate C) {D : Discrete G ⥤ BraidedAut k C} [D.Monoidal]
    (i : D ≅ hb.action ⋙ (boundaryEquivalence k C nd).functor)
    {a : P.Reassociation} {ha : P.CompatibleReassociation a}
    (hi : hb.CompatibleAction nd i ha)
local notation "S" g:max => picard b hb g
local notation "E" => CategoryTheory.Equivalence.functor (boundaryEquivalence k C nd)
local notation "x" => sectionTwist hb nd i ha hi

theorem trivial_component (j : P.ProductIso P) (p : j.PreservesCharge b b)
    (q : j.PreservesTwist (hb.sectionTwist nd i ha hi) (hb.sectionTwist nd i ha hi)) (g : G) :
    Nonempty ((j.J g).functor ≅ BimoduleFunctor.id C C (P.piece g).carrier) := by
  let e : ModuleEquivalence C (S g).carrier (S g).carrier :=
    { toModuleFunctor := (j.J g).functor.toModuleFunctor
      isEquivalence := (j.J g).toEquivalence.isEquivalence_functor }
  have u := (hb.sectionCharge_iff hb nd i i g e).mp (q g)
  have w : ofEquivalence e = 𝟙 (S g) := by
    apply (E).map_injective
    apply (cancel_epi (i.hom.app (Discrete.mk g))).mp
    erw [(E).map_id,Category.comp_id]
    exact u
  obtain ⟨r⟩ := (ofEquivalence_eq_iff e (ModuleEquivalence.refl C (S g).carrier)).mp w
  refine ⟨BimoduleFunctor.isoMk (ModuleFunctor.forget.mapIso r) r.hom.comm ?_⟩
  intro X m
  let t : j.F g ≅ 𝟭 (P.piece g).carrier := ModuleFunctor.forget.mapIso r
  change μₗ (j.F g) X m ≫ t.hom.app (m ⊙ᵣ X.unmop) = t.hom.app m ⊵ᵣ X.unmop ≫ 𝟙 _
  have l : μₗ (j.F g) X.unmop m ≫ t.hom.app (X.unmop ⊙ₗ m) =
      X.unmop ⊴ₗ t.hom.app m ≫ 𝟙 _ := r.hom.comm X.unmop m
  apply (cancel_epi (b.iso g X.unmop ((j.F g).obj m)).hom).mp
  erw [← reassoc_of% p g X.unmop m,t.hom.naturality,← Category.assoc,l,
    Category.comp_id,Category.comp_id,Functor.id_map,b.natural]

theorem liftClasses_injective [Finite G] :
    Function.Injective (liftClasses hb (hb.sectionTwist nd i ha hi)) := by
  intro r s
  refine Quotient.inductionOn₂ r s ?_
  intro u v w
  obtain ⟨j,h,p,q⟩ := (u.lifted_class_iff hb hb (x) (x) v).mp w
  exact j.classOf_eq_of_trivialized u v h (fun g => (hb.trivial_component nd i hi j p q g).some)

end CatLib.PicardMultiplication.NeutralCharge.Positive
