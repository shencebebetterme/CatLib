/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:30:14 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PicardComponentEquivalence
public import CatLib.TwoCategory.Modules.Relative.Comparison

/-! # Comparing a charged multiplication with the relative Picard product

The universal comparison of the two pairings is a bimodule equivalence.
The hexagon determines its charge on pure pairs, hence everywhere by
right exactness. Consequently this comparison comes from the positive
lift of the underlying left equivalence.
-/

@[expose] public section
noncomputable section
namespace CatLib
open CategoryTheory MonoidalCategory MonoidalOpposite MonoidalLeftAction
open Functor.LaxLeftLinear PicardModule
open scoped MonoidalLeftAction MonoidalRightAction
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
  Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4500
set_option synthInstance.maxSize 4096
universe u

variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G]
    {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]

namespace PicardMultiplication.NeutralCharge.Positive
variable {P : PicardMultiplication k G C} {b : P.NeutralCharge} (hb : b.Positive) (g h : G)
local notation "S" a:max => picard b hb a
local notation "J" a:max => equivalence hb a
local notation "M" a:max => FiniteSemisimpleBimoduleCategory.carrier (P.piece a)

/-- The charge on the tautological comparison is the original charge. -/
theorem through_equivalence (X : C) (m : M g) :
    (through.{u,u+1} (J g) X m).hom = (b.iso g X m).hom := by
  have e := through_spec.{u,u+1} (J g) X m
  change 𝟙 _ ≫ (through.{u,u+1} (J g) X m).hom = (b.iso g X m).hom at e
  exact (Category.id_comp _).symm.trans e

variable {D : PicardModule k C}


/-- The universal property of the relative product compares the two outputs. -/
theorem exists_comparison (V : BimoduleTensorProduct.{u,u+1} k C C C
    (S g).fusionBimodule.carrier (S h).fusionBimodule.carrier D.fusionBimodule.carrier) :
    ∃ K : BimoduleCategoryEquivalence C C (M (g*h)) D.fusionBimodule.carrier,
      (P.product g h).IsProductMap V (J g) (J h) K := by
  let := (P.piece g).functor_linear (S g).fusionBimodule (J g).functor
  let := (P.piece h).functor_linear (S h).fusionBimodule (J h).functor
  let T := P.product g h
  let W := V.ofSourceEquivalence (J g) (J h)
  let L := P.piece (g*h)
  let B := D.fusionBimodule
  exact ⟨T.comparisonEquivalence W L.leftBy L.rightBy B.leftBy B.rightBy, _,
    T.comparisonEquivalence_linear W L.leftBy L.rightBy B.leftBy B.rightBy⟩

/-- Both products intertwine the input charges, so the output comparison
also intertwines them. Pure pairs suffice to test the identity. -/
theorem through_output
    {U : BimoduleTensorProduct.{u,u+1} k C C C
      (picard b hb g).fusionBimodule.carrier (picard b hb h).fusionBimodule.carrier D.fusionBimodule.carrier}
    (K : BimoduleCategoryEquivalence C C (M (g*h)) D.fusionBimodule.carrier)
    (p : (P.product g h).IsProductMap U (J g) (J h) K)
    (s : IsModuleProduct.{u,u+1} U) (X : C) (x : M (g*h)) :
    (through.{u,u+1} K X x).hom = (b.iso (g*h) X x).hom := by
  let L := P.piece (g*h)
  let T := P.product g h
  let v : actionLeft L.carrier X ⟶ MonoidalRightAction.actionRight L.carrier X :=
    ⟨fun y => (through.{u,u+1} K X y).hom, fun _ _ f => through_naturality.{u,u+1} K X f⟩
  let w : actionLeft L.carrier X ⟶ MonoidalRightAction.actionRight L.carrier X :=
    ⟨fun y => (b.iso (g*h) X y).hom, fun _ _ f => b.natural (g*h) X f⟩
  have q := through_pair.{u,u+1} (A := S g) (B := S h) (D := D) (J g) (J h) K (l := T.outer) (r := U.outer)
    ⟨p.choose,p.choose_spec⟩ s X
  have wv : v = w := by
    apply T.toRelativeDeligneTensorProduct.ext_of_rightExact (L.leftBy X) (L.rightBy X)
    intro m n
    apply (cancel_mono (T.outer.rightIso m n X).hom).mp
    have a := q m n
    rw [through_equivalence,through_equivalence] at a
    exact a.trans (b.pair g h X m n).symm
  exact NatTrans.congr_app wv x

/-- A comparison which carries the charge to the tautological one is
the canonical positive lift of its underlying left equivalence. -/
theorem factors (K : BimoduleCategoryEquivalence C C (M g) D.fusionBimodule.carrier)
    (q : ∀ X x, (through.{u,u+1} K X x).hom = (b.iso g X x).hom) :
    ∃ e : ModuleEquivalence C (S g).carrier D.carrier,
      Nonempty (K.functor ≅ ((J g).trans ((S g).bimoduleEquivalence D e)).functor) := by
  let e : ModuleEquivalence C (S g).carrier D.carrier :=
    { toModuleFunctor := K.functor.toModuleFunctor
      isEquivalence := K.toEquivalence.isEquivalence_functor }
  refine ⟨e, ⟨BimoduleFunctor.isoMk (Iso.refl K.functor.toFunctor) ?_ ?_⟩⟩
  · intro X m
    let F := K.functor.toFunctor
    change μₗ F X m ≫ 𝟙 _ = X ⊴ₗ 𝟙 _ ≫ μₗ F X m ≫ F.map (𝟙 _)
    rw [actionHomRight_id,Category.id_comp,F.map_id]
  · intro X m
    let F := K.functor.toFunctor
    change μₗ F X m ≫ 𝟙 _ =
      X.unmop ⊴ₗ 𝟙 _ ≫ μₗ F X.unmop m ≫ F.map (b.iso g X.unmop m).hom
    rw [Category.comp_id,actionHomRight_id,Category.id_comp,← q,through_spec]

/-- The tensor comparison, expressed in the Picard groupoid. -/
theorem exists_multiplier (nd : IsMugerNondegenerate C) :
    ∃ e : ModuleEquivalence C (S (g*h)).carrier ((S g).product (S h)).carrier,
      (P.product g h).IsProductMap (relativeProduct.{u,u+1} nd (S g) (S h))
        (J g) (J h) ((J (g*h)).trans ((S (g*h)).bimoduleEquivalence _ e)) := by
  obtain ⟨K,p⟩ := hb.exists_comparison g h (relativeProduct.{u,u+1} nd (S g) (S h))
  obtain ⟨e,⟨i⟩⟩ := hb.factors (g*h) K
    (hb.through_output g h K p (relativeProduct_isModuleProduct.{u,u+1} nd))
  exact ⟨e,p.of_iso (Iso.refl _) (Iso.refl _) i⟩

end PicardMultiplication.NeutralCharge.Positive
end CatLib
