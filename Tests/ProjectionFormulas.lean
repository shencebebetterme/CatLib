/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 15:13:35 +08:00
-/
module

import CatLib.TensorCategory.ExactSequence.Central.Kleisli
import CatLib.TensorCategory.ExactSequence.Central.MonoidalKleisli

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
