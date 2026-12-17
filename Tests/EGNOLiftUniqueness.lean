/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:20:09 +08:00
-/
import CatLib.FusionCategory.GoodReduction.LiftUniqueness

open CatLib CategoryTheory IsLocalRing CatLib.FusionMultiplicity.Rules

variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {N : CatLib.FusionMultiplicity.Rules I M}
    {R k : Type} [CommRing R] [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    [Field k] [IsAlgClosed k] (f : R →+* k) (surj : Function.Surjective f)
    (D : N.Recoupling k) [RigidCategory D.Space]
    (s : ∀ i : SimpleClass D.Space, i.rep ≅ (doubleDual D.Space).obj i.rep)
    (hn : categoricalDimOfIso k s ≠ 0)
    (A B : N.Recoupling R) (ha : A.map f = D) (hb : B.map f = D)
include surj hn ha hb

example : ∃ u : N.VertexGauge R, mapGauge f u = 1 ∧ u • A = B :=
  Recoupling.unique_lift_of_dimension_ne_zero f surj D s hn A B ha hb

example {K : Type} [Field K] (g : R →+* K) :
    ∃ E : (A.map g).Space ≌ (B.map g).Space,
      E.functor.Linear K ∧ Nonempty E.functor.Monoidal :=
  Recoupling.equivalent_lifts_of_dimension_ne_zero f surj D s hn A B ha hb g

#print axioms DavydovYetter.HasSplitCentralUnit.of_dimension_ne_zero
#print axioms DavydovYetter.subsingleton_H3_of_dimension_ne_zero
#print axioms Recoupling.infinitesimallyRigid_of_dimension_ne_zero
#print axioms Affine.LiftsResidueTangents.adjust
#print axioms Affine.LiftsResidueTangents.lift_small
#print axioms Affine.LiftsResidueTangents.formal_lift
#print axioms Recoupling.liftsResidueTangents
#print axioms Recoupling.gauge_of_common_reduction
#print axioms Recoupling.unique_lift_of_dimension_ne_zero
#print axioms Recoupling.equivalent_lifts_of_dimension_ne_zero
