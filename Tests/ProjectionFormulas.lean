/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 15:13:35 +08:00
-/
module

import CatLib.TensorCategory.ExactSequence.Central.Kleisli
import CatLib.TensorCategory.ExactSequence.Central.MonoidalKleisli
import CatLib.CategoryTheory.Monoidal.EilenbergMoore.Projection
import CatLib.CategoryTheory.Monoidal.EilenbergMoore.Associator
import CatLib.TensorCategory.ExactSequence.Central.MonoidalAlgebras
import CatLib.TensorCategory.ExactSequence.Central.ComparisonEquivalence
import CatLib.TensorCategory.ExactSequence.Central.CentralProduct
import CatLib.TensorCategory.ExactSequence.Central.Local.Projection
import CatLib.TensorCategory.ExactSequence.Central.Local.Arbitrary

/-! # Projection formulas and induced functors on centers of monoidal categories

Johannes Flake, Robert Laugwitz and Sebastian Posur,
[arXiv:2402.10094v1](https://arxiv.org/abs/2402.10094v1).
-/

open CatLib

-- Section 3, including Corollary 3.19.
#print axioms TensorFunctor.projLeft
#print axioms TensorFunctor.projRight
#print axioms TensorFunctor.projLeft_counit
#print axioms TensorFunctor.projRight_counit
#print axioms TensorFunctor.ProjectionFormula
#print axioms TensorFunctor.rigidProjection

-- Theorem 4.10 and Corollary 4.11. The relative lift precedes restriction.
#print axioms RelativeCenter.rightCrossing_counit
#print axioms RelativeCenter.rightCrossing_tensor
#print axioms RelativeCenter.right_transpose
#print axioms RelativeCenter.liftRight
#print axioms RelativeCenter.induced
#print axioms RelativeCenter.induced_obj
#print axioms RelativeCenter.induced_map
#print axioms RelativeCenter.induced_crossing
#print axioms RelativeCenter.induced_ε
#print axioms RelativeCenter.induced_μ
#print axioms RelativeCenter.inducedBraided

-- Section 5 for the monad of a strong monoidal left adjoint.
#print axioms KleisliComparison.comparison
#print axioms KleisliComparison.monoidal
#print axioms KleisliComparison.strong
#print axioms KleisliComparison.freeStrong
#print axioms KleisliComparison.freeIso
#print axioms KleisliComparison.forgetIso
#print axioms KleisliComparison.transpose
#print axioms KleisliComparison.counit
#print axioms KleisliComparison.free_monoidal
#print axioms KleisliComparison.forget_monoidal
#print axioms KleisliComparison.projLeft_eq
#print axioms KleisliComparison.projRight_eq
#print axioms KleisliComparison.projection
#print axioms KleisliComparison.equivalence
#print axioms KleisliComparison.centers

-- Theorem C, starting with an abstract monoidal monad.
#print axioms IsMonoidalMonad
#print axioms MonoidalKleisli.unit_monoidal
#print axioms MonoidalKleisli.mul_monoidal
#print axioms MonoidalKleisli.times
#print axioms MonoidalKleisli.times_comp
#print axioms MonoidalKleisli.pure_times
#print axioms MonoidalKleisli.times_assoc
#print axioms MonoidalKleisli.monoidal
#print axioms MonoidalKleisli.free
#print axioms MonoidalKleisli.forget
#print axioms MonoidalKleisli.adjunction
#print axioms MonoidalKleisli.forget_one
#print axioms MonoidalKleisli.forget_tensor
#print axioms MonoidalKleisli.recovery
#print axioms MonoidalKleisli.multiplication
#print axioms MonoidalKleisli.ofAdjunction
#print axioms MonoidalKleisli.transpose_tensor
#print axioms MonoidalKleisli.tensor_square
#print axioms MonoidalKleisli.strongComparison
#print axioms MonoidalKleisli.free_square
#print axioms MonoidalKleisli.forget_square
#print axioms MonoidalKleisli.factor
#print axioms MonoidalKleisli.uniqueIso
#print axioms MonoidalKleisli.uniqueIso_eq
#print axioms MonoidalKleisli.unique_monoidal
#print axioms MonoidalKleisli.left_projection
#print axioms MonoidalKleisli.right_projection
#print axioms MonoidalKleisli.projection

-- Section 6, reflexive presentations, tensor products and projection maps.
#print axioms MonoidalEM.creates
#print axioms MonoidalEM.has
#print axioms MonoidalEM.preserves
#print axioms MonoidalEM.algebra_beck
#print axioms MonoidalEM.Bilin
#print axioms MonoidalEM.Bilin.free_ext
#print axioms MonoidalEM.presentation
#print axioms MonoidalEM.universal
#print axioms MonoidalEM.desc
#print axioms MonoidalEM.fac
#print axioms MonoidalEM.hom_ext
#print axioms MonoidalEM.first_exact
#print axioms MonoidalEM.second_exact
#print axioms MonoidalEM.generators
#print axioms MonoidalEM.TriL.lift
#print axioms MonoidalEM.TriR.lift
#print axioms MonoidalEM.freeIso
#print axioms MonoidalEM.freeIso_eq
#print axioms MonoidalEM.InvertibleStrength
#print axioms MonoidalEM.left_iso
#print axioms MonoidalEM.right_iso

-- Reassociation on the two iterated products.
#print axioms MonoidalEM.forward_eq
#print axioms MonoidalEM.backward_eq
#print axioms MonoidalEM.q_epi
#print axioms MonoidalEM.associator

-- Lemmas 6.8, 6.13 and Proposition 6.11.
#print axioms MonoidalEM.leftUnit
#print axioms MonoidalEM.rightUnit
#print axioms MonoidalEM.triangle_law
#print axioms MonoidalEM.pentagon_law
#print axioms MonoidalEM.monoidal
#print axioms MonoidalEM.tensor_exact
#print axioms MonoidalEM.forget
#print axioms MonoidalEM.free
#print axioms MonoidalEM.free_unit
#print axioms MonoidalEM.free_tensor
#print axioms MonoidalEM.free_inv_gen
#print axioms MonoidalEM.adjunction
#print axioms MonoidalEM.tensorIso
#print axioms MonoidalEM.exact_monad
#print axioms MonoidalEM.left_eq
#print axioms MonoidalEM.right_eq
#print axioms MonoidalEM.strength
#print axioms MonoidalEM.projection

-- Theorems E and F, including the strong comparison on reflexive generators.
#print axioms MonoidalEM.comparison_bilin
#print axioms MonoidalEM.comparison
#print axioms MonoidalEM.comparison_one
#print axioms MonoidalEM.comparison_tensor
#print axioms MonoidalEM.forget_square
#print axioms MonoidalEM.free_square
#print axioms MonoidalEM.comparison_unique
#print axioms MonoidalEM.transpose
#print axioms MonoidalEM.algebra_comparison
#print axioms MonoidalEM.comparison_exact
#print axioms MonoidalEM.tensor_isIso
#print axioms MonoidalEM.tensor_free_isIso
#print axioms MonoidalEM.strong
#print axioms MonoidalEM.generated
#print axioms MonoidalEM.equivalence
#print axioms MonoidalEM.monoidalComparison
#print axioms MonoidalEM.crude_monadicity

-- The induced central monoid and the identification with the relative tensor product.
#print axioms TensorFunctor.centralUnit
#print axioms MonoidalEM.act_eq
#print axioms MonoidalEM.freeToModule_eq
#print axioms MonoidalEM.induced_action
#print axioms MonoidalEM.centralHom
#print axioms MonoidalEM.centralIso
#print axioms MonoidalEM.centralEquiv
#print axioms MonoidalEM.pullMonad
#print axioms MonoidalEM.pullMonad_monoidal
#print axioms MonoidalEM.change_strength
#print axioms MonoidalEM.changeMonoidal
#print axioms MonoidalEM.centralMonad
#print axioms MonoidalEM.central_monoidal
#print axioms MonoidalEM.left_canonical
#print axioms MonoidalEM.right_canonical
#print axioms MonoidalEM.exchange_canonical
#print axioms MonoidalEM.central_tensor
#print axioms MonoidalEM.balanced
#print axioms MonoidalEM.relative_product
#print axioms MonoidalEM.central_equivalence
#print axioms MonoidalEM.module_action
#print axioms MonoidalEM.module_tensor
#print axioms MonoidalEM.moduleStrong
#print axioms MonoidalEM.module_equivalence

-- Schauenburg's equivalence and Corollary G (6.28).
#print axioms CentralLocal.on_free
#print axioms CentralLocal.crossing
#print axioms CentralLocal.locality
#print axioms CentralLocal.central_action
#print axioms CentralLocal.localObj
#print axioms CentralLocal.comparison
#print axioms CentralLocal.forget_eq
#print axioms CentralLocal.fullyFaithful
#print axioms CentralLocal.quotient_action
#print axioms CentralLocal.descend
#print axioms CentralLocal.descend_iso
#print axioms CentralLocal.upstairs
#print axioms CentralLocal.recover_crossing
#print axioms CentralLocal.equivalence
#print axioms CentralLocal.inverse_crossing
#print axioms CentralLocal.braided_equivalence
#print axioms CentralLocal.laxBraided
#print axioms CentralLocal.forget_tensor
#print axioms CentralLocal.relative_braiding
#print axioms CentralLocal.comparison_monoidal
#print axioms CentralLocal.comparison_identity
#print axioms CentralLocal.projection_local

-- Arbitrary commutative central monoids (5.6 and 6.27).
#print axioms CommutingStrengths.tensor
#print axioms CommutingStrengths.from_left
#print axioms CommutingStrengths.from_right
#print axioms CommutingStrengths.mul
#print axioms CommutingStrengths.tensor_assoc
#print axioms CommutingStrengths.monoidal
#print axioms CentralStrength.rm
#print axioms CentralStrength.commute
#print axioms CentralStrength.strengths
#print axioms CentralStrength.monoidalMonad
#print axioms CentralStrength.tensorator
#print axioms CentralStrength.invertible
#print axioms CentralStrength.canonical
#print axioms CentralStrength.relative
#print axioms CentralStrength.schauenburg
#print axioms CentralStrength.comparison
