/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 04:58:53 +08:00
-/
module

public import CatLib.FusionCategory.Center.MoritaLeftCenter
public import CatLib.TensorCategory.Center.FiniteFullCenter

/-! # Morita classes of algebras in modular tensor categories

Liang Kong and Ingo Runkel, [arXiv:0708.1897](https://arxiv.org/abs/0708.1897).
-/

open CatLib FusionCenter

-- Theorem 1.1. The relative tensor products in AlgebraMoritaEquivalent
-- have the regular bimodules as their values.
#check AlgebraMoritaEquivalent
#check algebraMoritaEquivalent_iff
#check FullCenter.morita_iff_leftCenter
#check FullCenter.morita_iff_fullCenter
#check FullCenter.morita_iff
#check FullCenter.morita_iff_underlying

-- Definitions 2.4 and 2.6. The left center by its universal property.
#check IsLeftCenter
#check IsLeftCenter.unique
#check FullCenter.left_iff
#check FullCenter.isLeftCenter
#check FusionCenter.augmentation
#check doubledAlgebra
#check doubledMap_hom
#check doubledIso
#check doubledIso_counit
#check doubled_bijective
#check doubled_leftCenter
#check FullCenter.leftCenter_iso

-- Proposition 2.7(ii), haploidity and Frobenius–Perron dimensions.
#check Bimodule.simple_modules
#check FullCenter.lagrangian_of_simple
#check FullCenter.fpDim_of_simple

-- Section 3. Morita invariance.
#check FullCenter.moritaAlgebraIso
#check FullCenter.algebraIso_of_morita

-- Proposition 4.3. Present the product by its projections.
#check FullCenter.componentHom
#check FullCenter.component_eval
#check halfBraidingOfSubobject
#check central_kernel
#check FullCenter.stable_component
#check FullCenter.joint_mono
#check FullCenter.joint_isIso
#check FullCenter.inclusion_component
#check FullCenter.inclusion_other
#check FullCenter.sum_projections
#check FullCenter.block

-- Proposition 4.10(ii) and reconstruction in §4.
#check Bimodule.simple_of_haploid
#check Bimodule.haploid_representative
#check AlgebraBlock.factors
#check AlgebraBlock.iso_of_overlap
#check FullCenter.exists_component
#check FullCenter.reconstruct
#check FullCenter.moduleEquivalence_of_underlyingIso
#check FullCenter.morita_of_underlyingIso

-- Extension of the full center criterion to finite tensor categories.
#check FullCenter.adjointAlgebra_iso
#check FullCenter.indecomposable_of_simple
#check FullCenter.finite_morita_of_underlyingIso
#check FullCenter.finite_morita_iff
#check FullCenter.finite_morita_iff_underlying
#check FullCenter.ofFinite
#check FullCenter.finite_morita_iff_fullCenter
