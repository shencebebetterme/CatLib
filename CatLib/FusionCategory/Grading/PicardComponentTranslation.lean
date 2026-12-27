/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 17:33:42 +08:00
-/
module

public import CatLib.FusionCategory.Grading.PicardComponentProduct

/-! # Central transport for the product of charged components

Measure the product using the central translations pulled back from
the positive models. Its canonical comparison on the center is then
the coherent Picard tensorator followed by the recovered multiplication.
-/

@[expose] public section
noncomputable section
namespace CatLib.PicardMultiplication.NeutralCharge.Positive
open CategoryTheory MonoidalCategory PicardModule FiniteSemisimpleBimoduleCategory
attribute [local instance] Abelian.hasFiniteBiproducts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4500
set_option synthInstance.maxSize 4096
universe u

variable {k G : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Group G]
    {C : Type (u+1)} [Category.{u} C] [BraidedFusionCategory k C]
    {P : PicardMultiplication k G C} {b : P.NeutralCharge} (hb : b.Positive) (g h : G)
local notation "S" a:max => picard b hb a
local notation "J" a:max => equivalence hb a

/-- Specialize the sector universe so instance search need not solve an equation involving max. -/
local instance positiveDual (A : PicardModule k C) : A.fusionBimodule.rightActionDual.IsEquivalence :=
  PicardModule.transportRightActionDual.{u,u+1} A

/-- The central translations on the original component. -/
def comparison : CentralTranslationComparison (P.piece g).carrier
    ((S g).centralTransport ⋙ CenterOpposite.functor C) :=
  (S g).translation.pull (J g).functor (J g).toEquivalence.fullyFaithfulFunctor

theorem changeIso [ (P.piece g).rightActionDual.IsEquivalence ] :
    (hb.comparison g).changeIso (S g).translation (J g) = Iso.refl _ := by
  let : (Iso.refl (S g).centralTransport).hom.IsMonoidal :=
    inferInstanceAs (NatTrans.IsMonoidal (𝟙 (S g).centralTransport))
  apply CentralTranslationComparison.changeIso_unique
  apply (CentralTranslationComparison.preservedBy_reindex_iff_intertwines_pull _ _ _ _).mpr
  exact (hb.comparison g).intertwines_id

variable (nd : IsMugerNondegenerate C)

/-- The arrow from the relative Picard product to the component in product degree. -/
def multiply : (S g).product (S h) ⟶ S (g*h) :=
  inv (ofEquivalence (hb.exists_multiplier g h nd).choose)

/-- The recovered multiplication realizes the original universal product on the center. -/
theorem realizes :
    letI := monoidal k C nd
    (P.product g h).Realizes (hb.comparison g) (hb.comparison h) (hb.comparison (g*h))
      ((coherentTransport.{u,u+1} nd).mul (S g) (S h) ≪≫ (transportFunctor.{u,u+1} k C).mapIso (asIso (hb.multiply g h nd))) := by
  let := monoidal k C nd
  let D := (S g).product (S h)
  let e := (hb.exists_multiplier g h nd).choose
  let L := (S (g*h)).bimoduleEquivalence D e
  let K := (J (g*h)).trans L
  let (x : G) := (P.hasInverse x).rightActionDual_isEquivalence
  let := (P.piece g).functor_linear (S g).fusionBimodule (J g).functor
  let := (P.piece h).functor_linear (S h).fusionBimodule (J h).functor
  let := (P.piece (g*h)).functor_linear D.fusionBimodule K.functor
  obtain ⟨v,_,r⟩ := (P.product g h).exists_transport_iso (P.hasInverse (g*h))
    (hb.comparison g) (hb.comparison h) (hb.comparison (g*h))
  have q := (BimoduleTensorProduct.Realizes.change_iff r (relativeProduct_realizes.{u,u+1} nd (S g) (S h))
    (PicardModule.hasInverse.{u,u+1} D)
    ((hb.comparison g).changeIso (S g).translation (J g))
    ((hb.comparison h).changeIso (S h).translation (J h))
    ((hb.comparison (g*h)).changeIso D.translation K) (J g) (J h) K
    ((hb.comparison g).changeIso_preservedBy (S g).translation (J g))
    ((hb.comparison h).changeIso_preservedBy (S h).translation (J h))
    ((hb.comparison (g*h)).changeIso_preservedBy D.translation K)).mp
    (hb.exists_multiplier g h nd).choose_spec
  have a : (hb.comparison (g*h)).changeIso D.translation K =
      (transportFunctor.{u,u+1} k C).mapIso (asIso (ofEquivalence e)) := by
    rw [(hb.comparison (g*h)).changeIso_trans (S (g*h)).translation D.translation (J (g*h)) L,
      hb.changeIso, Iso.refl_trans]
    apply Iso.ext
    rfl
  rw [a,hb.changeIso,hb.changeIso] at q
  have q' : v.hom ≫ (transportFunctor.{u,u+1} k C).map (ofEquivalence e) =
      ((coherentTransport.{u,u+1} nd).mul (S g) (S h)).hom := by
    apply NatTrans.ext
    funext Z
    have y := NatTrans.congr_app q Z
    simp only [Iso.refl_hom,NatTrans.comp_app,Functor.whiskerRight_app,Functor.whiskerLeft_app,
      NatTrans.id_app,CategoryTheory.Functor.map_id,Functor.mapIso_hom,asIso_hom] at y
    erw [Category.id_comp,Category.id_comp] at y
    exact y
  suffices v = (coherentTransport.{u,u+1} nd).mul (S g) (S h) ≪≫
      (transportFunctor.{u,u+1} k C).mapIso (asIso (hb.multiply g h nd)) by rwa [← this]
  apply Iso.ext
  rw [Iso.trans_hom,Functor.mapIso_hom,asIso_hom,← q']
  change v.hom = (v.hom ≫ (transportFunctor.{u,u+1} k C).map (ofEquivalence e)) ≫ (transportFunctor.{u,u+1} k C).map (inv (ofEquivalence e))
  erw [Category.assoc,← Functor.map_comp,IsIso.hom_inv_id,CategoryTheory.Functor.map_id,Category.comp_id]

end CatLib.PicardMultiplication.NeutralCharge.Positive
