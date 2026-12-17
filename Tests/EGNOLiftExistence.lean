/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:52:09 +08:00
-/
import CatLib.FusionCategory.GoodReduction.LiftExistence

open CatLib CategoryTheory IsLocalRing CatLib.FusionMultiplicity.Rules

variable {I M : Type} [Fintype I] [DecidableEq I] [Fintype M] [DecidableEq M]
    {N : CatLib.FusionMultiplicity.Rules I M}
    {R k : Type} [CommRing R] [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    [Field k] [IsAlgClosed k] (f : R →+* k) (surj : Function.Surjective f)
    (D : N.Recoupling k) [RigidCategory D.Space]
    (s : ∀ i : SimpleClass D.Space, i.rep ≅ (doubleDual D.Space).obj i.rep)
    (hn : categoricalDimOfIso k s ≠ 0)
include surj hn

example : ∃ A : N.Recoupling R, A.map f = D :=
  Recoupling.exists_lift_of_dimension_ne_zero f surj D s hn

open CatLib.FusionMultiplicity.PentagonCoordinates

#print axioms DavydovYetter.PentagonFamily.exact_of_dimension_ne_zero
#print axioms closed_defect
#print axioms closed
#print axioms categorical_differential
#print axioms primitive
#print axioms closed_obstruction
#print axioms obstruction_sub_smul
#print axioms correct
#print axioms Affine.ResidueKernel.inverse_on_support
#print axioms lift_small
#print axioms adic_lift
#print axioms Recoupling.fourth_exact_of_dimension_ne_zero
#print axioms Recoupling.exists_lift_of_dimension_ne_zero
