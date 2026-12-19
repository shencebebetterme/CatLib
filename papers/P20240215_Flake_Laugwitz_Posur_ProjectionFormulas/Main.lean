/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 15:13:34 +08:00
-/
module

public import CatLib.TensorCategory.ExactSequence.Central.Kleisli
public import CatLib.TensorCategory.ExactSequence.Central.MonoidalKleisli
public import CatLib.CategoryTheory.Monoidal.EilenbergMoore.Projection
public import CatLib.CategoryTheory.Monoidal.EilenbergMoore.Associator
public import CatLib.TensorCategory.ExactSequence.Central.MonoidalAlgebras
public import CatLib.TensorCategory.ExactSequence.Central.ComparisonEquivalence
public import CatLib.TensorCategory.ExactSequence.Central.CentralProduct
public import CatLib.TensorCategory.ExactSequence.Central.Local.Projection
public import CatLib.TensorCategory.ExactSequence.Central.Local.Arbitrary

/-! # Projection formulas and induced functors on centers of monoidal categories

Johannes Flake, Robert Laugwitz and Sebastian Posur,
[arXiv:2402.10094v1](https://arxiv.org/abs/2402.10094v1).
-/

open CatLib

-- Section 3, including Corollary 3.19.
#check TensorFunctor.projLeft
#check TensorFunctor.projRight
#check TensorFunctor.projLeft_counit
#check TensorFunctor.projRight_counit
#check TensorFunctor.ProjectionFormula
#check TensorFunctor.rigidProjection

-- Theorem 4.10 and Corollary 4.11. The relative lift precedes restriction.
#check RelativeCenter.rightCrossing_counit
#check RelativeCenter.rightCrossing_tensor
#check RelativeCenter.right_transpose
#check RelativeCenter.liftRight
#check RelativeCenter.induced
#check RelativeCenter.induced_obj
#check RelativeCenter.induced_map
#check RelativeCenter.induced_crossing
#check RelativeCenter.induced_ε
#check RelativeCenter.induced_μ
#check RelativeCenter.inducedBraided

-- Section 5 for the monad of a strong monoidal left adjoint.
#check KleisliComparison.comparison
#check KleisliComparison.monoidal
#check KleisliComparison.strong
#check KleisliComparison.freeStrong
#check KleisliComparison.freeIso
#check KleisliComparison.forgetIso
#check KleisliComparison.transpose
#check KleisliComparison.counit
#check KleisliComparison.free_monoidal
#check KleisliComparison.forget_monoidal
#check KleisliComparison.projLeft_eq
#check KleisliComparison.projRight_eq
#check KleisliComparison.projection
#check KleisliComparison.equivalence
#check KleisliComparison.centers

-- Theorem C, starting with an abstract monoidal monad.
#check IsMonoidalMonad
#check MonoidalKleisli.unit_monoidal
#check MonoidalKleisli.mul_monoidal
#check MonoidalKleisli.times
#check MonoidalKleisli.times_comp
#check MonoidalKleisli.pure_times
#check MonoidalKleisli.times_assoc
#check MonoidalKleisli.monoidal
#check MonoidalKleisli.free
#check MonoidalKleisli.forget
#check MonoidalKleisli.adjunction
#check MonoidalKleisli.forget_one
#check MonoidalKleisli.forget_tensor
#check MonoidalKleisli.recovery
#check MonoidalKleisli.multiplication
#check MonoidalKleisli.ofAdjunction
#check MonoidalKleisli.transpose_tensor
#check MonoidalKleisli.tensor_square
#check MonoidalKleisli.strongComparison
#check MonoidalKleisli.free_square
#check MonoidalKleisli.forget_square
#check MonoidalKleisli.factor
#check MonoidalKleisli.uniqueIso
#check MonoidalKleisli.uniqueIso_eq
#check MonoidalKleisli.unique_monoidal
#check MonoidalKleisli.left_projection
#check MonoidalKleisli.right_projection
#check MonoidalKleisli.projection

-- Section 6, reflexive presentations, tensor products and projection maps.
#check MonoidalEM.creates
#check MonoidalEM.has
#check MonoidalEM.preserves
#check MonoidalEM.algebra_beck
#check MonoidalEM.Bilin
#check MonoidalEM.Bilin.free_ext
#check MonoidalEM.presentation
#check MonoidalEM.universal
#check MonoidalEM.desc
#check MonoidalEM.fac
#check MonoidalEM.hom_ext
#check MonoidalEM.first_exact
#check MonoidalEM.second_exact
#check MonoidalEM.generators
#check MonoidalEM.TriL.lift
#check MonoidalEM.TriR.lift
#check MonoidalEM.freeIso
#check MonoidalEM.freeIso_eq
#check MonoidalEM.InvertibleStrength
#check MonoidalEM.left_iso
#check MonoidalEM.right_iso

-- Reassociation on the two iterated products.
#check MonoidalEM.forward_eq
#check MonoidalEM.backward_eq
#check MonoidalEM.q_epi
#check MonoidalEM.associator

-- Lemmas 6.8, 6.13 and Proposition 6.11.
#check MonoidalEM.leftUnit
#check MonoidalEM.rightUnit
#check MonoidalEM.triangle_law
#check MonoidalEM.pentagon_law
#check MonoidalEM.monoidal
#check MonoidalEM.tensor_exact
#check MonoidalEM.forget
#check MonoidalEM.free
#check MonoidalEM.free_unit
#check MonoidalEM.free_tensor
#check MonoidalEM.free_inv_gen
#check MonoidalEM.adjunction
#check MonoidalEM.tensorIso
#check MonoidalEM.exact_monad
#check MonoidalEM.left_eq
#check MonoidalEM.right_eq
#check MonoidalEM.strength
#check MonoidalEM.projection

-- Theorems E and F, including the strong comparison on reflexive generators.
#check MonoidalEM.comparison_bilin
#check MonoidalEM.comparison
#check MonoidalEM.comparison_one
#check MonoidalEM.comparison_tensor
#check MonoidalEM.forget_square
#check MonoidalEM.free_square
#check MonoidalEM.comparison_unique
#check MonoidalEM.transpose
#check MonoidalEM.algebra_comparison
#check MonoidalEM.comparison_exact
#check MonoidalEM.tensor_isIso
#check MonoidalEM.tensor_free_isIso
#check MonoidalEM.strong
#check MonoidalEM.generated
#check MonoidalEM.equivalence
#check MonoidalEM.monoidalComparison
#check MonoidalEM.crude_monadicity

-- The induced central monoid and the identification with the relative tensor product.
#check TensorFunctor.centralUnit
#check MonoidalEM.act_eq
#check MonoidalEM.freeToModule_eq
#check MonoidalEM.induced_action
#check MonoidalEM.centralHom
#check MonoidalEM.centralIso
#check MonoidalEM.centralEquiv
#check MonoidalEM.pullMonad
#check MonoidalEM.pullMonad_monoidal
#check MonoidalEM.change_strength
#check MonoidalEM.changeMonoidal
#check MonoidalEM.centralMonad
#check MonoidalEM.central_monoidal
#check MonoidalEM.left_canonical
#check MonoidalEM.right_canonical
#check MonoidalEM.exchange_canonical
#check MonoidalEM.central_tensor
#check MonoidalEM.balanced
#check MonoidalEM.relative_product
#check MonoidalEM.central_equivalence
#check MonoidalEM.module_action
#check MonoidalEM.module_tensor
#check MonoidalEM.moduleStrong
#check MonoidalEM.module_equivalence

-- Schauenburg's equivalence and Corollary G (6.28).
#check CentralLocal.on_free
#check CentralLocal.crossing
#check CentralLocal.locality
#check CentralLocal.central_action
#check CentralLocal.localObj
#check CentralLocal.comparison
#check CentralLocal.forget_eq
#check CentralLocal.fullyFaithful
#check CentralLocal.quotient_action
#check CentralLocal.descend
#check CentralLocal.descend_iso
#check CentralLocal.upstairs
#check CentralLocal.recover_crossing
#check CentralLocal.equivalence
#check CentralLocal.inverse_crossing
#check CentralLocal.braided_equivalence
#check CentralLocal.laxBraided
#check CentralLocal.forget_tensor
#check CentralLocal.relative_braiding
#check CentralLocal.comparison_monoidal
#check CentralLocal.comparison_identity
#check CentralLocal.projection_local

-- Arbitrary commutative central monoids (5.6 and 6.27).
#check CommutingStrengths.tensor
#check CommutingStrengths.from_left
#check CommutingStrengths.from_right
#check CommutingStrengths.mul
#check CommutingStrengths.tensor_assoc
#check CommutingStrengths.monoidal
#check CentralStrength.rm
#check CentralStrength.commute
#check CentralStrength.strengths
#check CentralStrength.monoidalMonad
#check CentralStrength.tensorator
#check CentralStrength.invertible
#check CentralStrength.canonical
#check CentralStrength.relative
#check CentralStrength.schauenburg
#check CentralStrength.comparison
