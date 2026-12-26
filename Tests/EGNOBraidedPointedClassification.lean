/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 02:08:08 +08:00
-/
import CatLib.CategoryTheory.Monoidal.SkeletalBraidedFunctor
import CatLib.FusionCategory.Pointed.BraidedReconstruction
import CatLib.Models.GradedVec.Twist.BraidedPushforward

open CatLib CatLib.AbelianThreeCocycle

#print axioms braidedFunctor_iff
#print axioms braidedFunctor_unique
#print axioms GradedVec.twistedBraiding
#print axioms self_line
#print axioms exists_braided_realization
#print axioms braided_equivalent_iff_isometry
#print axioms GradedVec.exists_braiding_cocycle
#print axioms PointedFusionCategory.exists_braidedGradedEquivalence

-- Even for infinite degree groups, a marked equivalence can be realized
-- without a further permutation of the lines.
example {k G : Type} [Field k] [CommGroup G] (v w : cocycles G kˣ)
    (h : (QuotientGroup.mk v : Cohomology G kˣ) = QuotientGroup.mk w) :
    letI := GradedVec.twistedBraiding v.property
    letI := GradedVec.twistedBraiding w.property
    ∃ E : LinearBraidedEquivalence k (Vec v) (Vec w),
      ∀ a, Nonempty (E.equiv.functor.obj (GradedVec.line k a) ≅ GradedVec.line k a) := by
  refine (exists_equivalence_on_lines_iff v w (MulEquiv.refl G)).mpr ?_
  exact h.trans (pullClass_id _).symm

#print axioms exists_braided_realization_of_isAlgClosed
#print axioms braided_equivalent_iff_pullClass
#print axioms exists_functor_iff_pullClass
