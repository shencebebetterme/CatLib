/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.CategoryTheory.BoundedMonad
public import CatLib.TensorCategory.Equivariantization.Derived
public import CatLib.TensorCategory.Equivariantization.BoundedEquivalence

/-! # A note on separable functors and monads

Xiao-Wu Chen (2014). [Source](https://arxiv.org/abs/1403.1332)

Characterize separable right adjoints, prove derived comparison for exact
separable monads, and compare equivariance before and after bounded derivation.

[Paper 85 · scope and proofs](../../docs/papers/Higher.md#p85)
-/

open CategoryTheory CatLib CatLib.TwoCategory

#check MonadSeparation.counitSection_counit
#check MonadSeparation.algebraSplitting
#check SeparableMonad.splittingInCat
#check SeparableMonad.separable_iff_splits_in_cat
#check FunctorSeparation
#check FunctorSeparation.iff_counit
#check FunctorSeparation.iff_retract
#check FunctorSeparation.monad
#check FunctorSeparation.iff_forget
#check bijective_on_retracts
#check karoubiEquivalence_iff
#check equivalence_iff_karoubi
#check FunctorSeparation.iff_comparison
#check FunctorSeparation.iff_monadic
#check EquivariantObject.strict_comparison
#check EquivariantObject.OrbitCoproduct.strictly_monadic
#check EquivariantObject.average_order
#check EquivariantObject.separable_orbit

-- Lemma 4.4(3). Construct cones by splitting projectors on induced triangles.
#check FunctorSeparation.map_distinguished_iff
#check EquivariantObject.distinguished_iff_forget
#check distinguished_of_retract
#check distinguished_of_coproduct
#check FunctorSeparation.complete_projector
#check FunctorSeparation.pretriangulatedOfRetracts
#check EquivariantObject.idempotentComplete
#check EquivariantObject.hasShift
#check EquivariantObject.OrbitCoproduct.forget_triangle_distinguished
#check EquivariantObject.pretriangulated
#check EquivariantObject.existsUnique_pretriangulated

-- Remark 4.2. The unbounded derived comparison detects triangles on
-- underlying objects. Only the source needs to split idempotents.
#check FunctorSeparation.derivedAdjunction
#check FunctorSeparation.derived
#check FunctorSeparation.triangleComparison
#check MonadSeparation.derived_comparison
#check MonadSeparation.forget_distinguished_iff
#check MonadSeparation.derivedTriangleComparison
#check EquivariantObject.derived_orbit_comparison
#check EquivariantObject.derivedOrbitTriangleComparison

-- Proposition 4.1. Idempotents split on bounded objects by truncation.
#check SplitsIdempotentsAt.split_middle
#check CatLib.TStructure.heart_admissible
#check CatLib.TStructure.abelianHeart
#check CatLib.TStructure.bounded_idempotentComplete
#check BoundedDerived.adjunction
#check BoundedDerived.comparison
#check MonadSeparation.boundedMonadIso
#check MonadSeparation.bounded_comparison
#check MonadSeparation.bounded_forget_distinguished_iff
#check MonadSeparation.boundedTriangleComparison

-- Proposition 4.5. Equivariance before and after bounded derivation.
#check DerivedCoherence.assoc
#check CategoricalGroupAction.boundedAction
#check EquivariantObject.boundedEquivariantComparison
#check DerivedCoherence.derivedCofanColimit
#check EquivariantObject.bounded_induction_free
#check bounded_bijective_nsmul
#check FunctorSeparation.factor_equivalence
#check EquivariantObject.bounded_equivariant_equivalence
#check EquivariantObject.boundedComparison_exact
#check EquivariantObject.boundedEquivariantTriangleComparison
