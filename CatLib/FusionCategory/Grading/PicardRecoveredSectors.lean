/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:36:55 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PicardComponentAction
public import CatLib.FusionCategory.Grading.PicardSectorObstruction

/-! # Recovering the prescribed sector products

For the Picard action extracted from positively charged sectors, the
original products are the balanced tensor products specified by the
action. This remains true under monoidal comparison to a restricted
action, including the change of universe of the grading group.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardMultiplication.NeutralCharge.Positive
open CategoryTheory MonoidalCategory PicardModule Functor.LaxMonoidal
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 4500
set_option synthInstance.maxSize 4096
universe u

variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G]
    {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]
    {P : PicardMultiplication k G C} {b : P.NeutralCharge} (hb : b.Positive)
    (nd : IsMugerNondegenerate C)
    {a : P.Reassociation} (ha : P.CompatibleReassociation a)

local notation "S" a:max => picard b hb a
local notation "J" a:max => equivalence hb a

attribute [local instance] positiveDual

/-- Central transport of a change from the original sector to any
positive model, with a specified left module equivalence. -/
theorem changeIso_lift (g : G) [ (P.piece g).rightActionDual.IsEquivalence ]
    {M : PicardModule k C} (e : ModuleEquivalence C (S g).carrier M.carrier) :
    (hb.comparison g).changeIso M.translation ((J g).trans ((S g).bimoduleEquivalence M e)) =
      (transportFunctor.{u,u+1} k C).mapIso (asIso (ofEquivalence e)) := by
  rw [(hb.comparison g).changeIso_trans (S g).translation M.translation (J g),
    hb.changeIso, Iso.refl_trans]
  apply Iso.ext
  rfl

/-- A positive change of the left module does not alter the original charge. -/
theorem through_lift (g : G) {M : PicardModule k C}
    (e : ModuleEquivalence C (S g).carrier M.carrier) (X : C) (m : (P.piece g).carrier) :
    through.{u,u+1} ((J g).trans ((S g).bimoduleEquivalence M e)) X m = b.iso g X m := by
  let L := (J g).trans ((S g).bimoduleEquivalence M e)
  let T := L.functor.toFunctor
  let : T.IsEquivalence := L.toEquivalence.isEquivalence_functor
  apply Iso.ext
  apply T.map_injective
  apply (cancel_epi (Functor.LaxLeftLinear.μₗ T X m)).mp
  rw [through_spec]
  let F := e.toFunctor
  change Functor.LaxLeftLinear.μₗ F X m ≫ F.map (b.iso g X m).hom =
    (Functor.LaxLeftLinear.μₗ F X m ≫ F.map (𝟙 _)) ≫ F.map (b.iso g X m).hom
  rw [F.map_id,Category.comp_id]

omit [IsAlgClosed k] [CharZero k] in
theorem ext_charge {x y : P.NeutralCharge}
    (w : ∀ g X m, x.iso g X m = y.iso g X m) : x = y := by
  have q : x.iso = y.iso := funext fun g => funext fun X => funext fun m => w g X m
  cases x
  cases y
  cases q
  rfl

variable {H : Type*} [Group H] (F : Discrete H ⥤ PicardModule k C)
    [@Functor.Monoidal _ _ _ _ _ (monoidal k C nd) F] (ι : G →* H)
local notation "R" a:max => F.obj (Discrete.mk (ι a))

/-- Recover all prescribed products from the identification of Picard actions. -/
theorem exists_normalization
    (w : letI := monoidal k C nd
         letI := hb.actionMonoidal nd ha
         MonoidallyIsomorphic hb.action (Discrete.monoidalFunctor ι ⋙ F)) :
    ∃ (K : ∀ g, BimoduleCategoryEquivalence C C (P.piece g).carrier (R g).fusionBimodule.carrier)
      (p : ∀ g h, (P.product g h).IsProductMap (restrictedTensor nd F ι g h) (K g) (K h) (K (g*h))),
      normalizedCharge K p = b := by
  let := monoidal k C nd
  let := hb.actionMonoidal nd ha
  obtain ⟨i,hi⟩ := w
  choose e he using fun g : G => ofEquivalence_surjective (M := S g) (N := R g)
    (i.hom.app (Discrete.mk g))
  let K (g : G) := (J g).trans ((S g).bimoduleEquivalence (R g) (e g))
  refine ⟨K, fun g h => ?_, ext_charge (fun x => hb.through_lift x (e x))⟩
  let (x : G) := (P.hasInverse x).rightActionDual_isEquivalence
  let (x : G) := (P.piece x).functor_linear (R x).fusionBimodule (K x).functor
  refine ((hb.realizes g h nd).change_iff
    (sectorTensorTo_realizes.{u,u+1} nd F (map_mul ι g h))
    (PicardModule.hasInverse.{u,u+1} (R (g*h)))
    ((hb.comparison g).changeIso (R g).translation (K g))
    ((hb.comparison h).changeIso (R h).translation (K h))
    ((hb.comparison (g*h)).changeIso (R (g*h)).translation (K (g*h))) (K g) (K h) (K (g*h))
    ((hb.comparison g).changeIso_preservedBy (R g).translation (K g))
    ((hb.comparison h).changeIso_preservedBy (R h).translation (K h))
    ((hb.comparison (g*h)).changeIso_preservedBy (R (g*h)).translation (K (g*h)))).mpr ?_
  have q (x : G) : (hb.comparison x).changeIso (R x).translation (K x) =
      (transportFunctor.{u,u+1} k C).mapIso (asIso (i.hom.app (Discrete.mk x))) := by
    apply Iso.ext
    rw [Functor.mapIso_hom,asIso_hom,← he]
    have v := congrArg Iso.hom (hb.changeIso_lift x (e x))
    exact v
  rw [q,q,q]
  exact (coherentTransport.{u,u+1} nd).mul_natural_of_square
    (μ hb.action (Discrete.mk g) (Discrete.mk h))
    (μ (Discrete.monoidalFunctor ι ⋙ F) (Discrete.mk g) (Discrete.mk h))
    _ _ _ (NatTrans.IsMonoidal.tensor (τ := i.hom) (Discrete.mk g) (Discrete.mk h))

theorem isSectorMultiplication
    (w : letI := monoidal k C nd
         letI := hb.actionMonoidal nd ha
         MonoidallyIsomorphic hb.action (Discrete.monoidalFunctor ι ⋙ F)) :
    IsSectorMultiplication nd F ι P := by
  obtain ⟨K,p,_⟩ := hb.exists_normalization nd ha F ι w
  exact ⟨K,p⟩

end CatLib.PicardMultiplication.NeutralCharge.Positive
