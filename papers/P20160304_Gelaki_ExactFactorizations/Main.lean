/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 22:23:06 +08:00
-/
module

public import CatLib.FusionCategory.Deligne.ExactFactorization

/-! # Exact factorizations and extensions of fusion categories

Shlomo Gelaki, [arXiv:1603.01568v2](https://arxiv.org/abs/1603.01568v2).
See the [guide](README.md) for scope.
-/

open CatLib.ClosedSimpleClasses

-- Definitions 3.1 and 3.4, Lemma 3.2 and Corollary 3.3.
#check productSupport
#check Factors
#check productFPDim_mul_inf
#check factorization_bound
#check factors_iff_dim
#check ExactFactorization
#check ExactFactorization.symm
#check exactFactorization_iff_dim

-- Lemma 3.7 and Theorem 3.8.
#check tensorProduct_hom_finrank
#check simple_tensorProduct
#check mixed_product_injective
#check UniqueSimpleProducts
#check exactFactorization_iff
#check ExactFactorization.labelEquiv
#check ExactFactorization.repIso

-- Corollary 3.9.
#check projective_of_unit_intersection
#check CatLib.DeligneTensorProduct.monoidalLift
#check ExactFactorization.isEquivalence_lift
#check ExactFactorization.tensor_equivalence
