/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 04:58:53 +08:00
-/
module

public import CatLib.FusionCategory.Center.MoritaLeftCenter
public import CatLib.TensorCategory.Center.FiniteFullCenter
public import CatLib.TensorCategory.Module.TraceForm.Isomorphism
public import CatLib.TensorCategory.Module.TraceForm.Reflection
public import CatLib.TensorCategory.Module.TraceForm.SimpleModule
public import CatLib.FusionCategory.Center.NondegenerateRepresentative
public import CatLib.FusionCategory.Center.FullCenterDimension
public import CatLib.FusionCategory.Center.FullCenterFactors
public import CatLib.FusionCategory.Morita.RelativeEndFormula
public import CatLib.FusionCategory.Morita.LeftEnd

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

-- Lemma 2.3. The regular trace and the canonical symmetric Frobenius structure.
#check CatLib.FrobeniusPairing.Symmetric
#check CatLib.FrobeniusPairing.matrix_symmetric
#check CatLib.FrobeniusPairing.regularTrace
#check CatLib.FrobeniusPairing.trace_unit
#check CatLib.FrobeniusPairing.trace_matrix
#check CatLib.FrobeniusPairing.trace_transpose
#check CatLib.FrobeniusPairing.trace_symmetric
#check CatLib.FrobeniusPairing.pairing_iso
#check CatLib.FrobeniusPairing.comul_action
#check CatLib.FrobeniusPairing.trace_window
#check CatLib.FrobeniusPairing.normalized_iff
#check CatLib.FrobeniusPairing.nondegenerate_of_normalized
#check CatLib.FrobeniusPairing.Nondegenerate
#check CatLib.FrobeniusPairing.traceIso
#check CatLib.FrobeniusPairing.canonical
#check CatLib.FrobeniusPairing.canonical_frobenius
#check CatLib.FrobeniusPairing.canonical_normalized
#check CatLib.FrobeniusPairing.canonical_comul
#check CatLib.FrobeniusPairing.canonical_counit
#check CatLib.FrobeniusPairing.separable
#check CatLib.FrobeniusPairing.nondegenerate_iff
#check CatLib.FrobeniusPairing.canonical_dimension
#check CatLib.FrobeniusPairing.special
#check CatLib.FrobeniusPairing.trace_natural
#check CatLib.FrobeniusPairing.transpose_natural
#check CatLib.FrobeniusPairing.nondegenerate_iff_iso
#check CatLib.FrobeniusPairing.canonical_iso

-- Equation (1.1) and its reflection.
#check CatLib.FrobeniusPairing.rightTrace
#check CatLib.FrobeniusPairing.right_symmetric
#check CatLib.FrobeniusPairing.comul_right
#check CatLib.FrobeniusPairing.reflection
#check CatLib.FrobeniusPairing.right_eq
#check CatLib.FrobeniusPairing.reflected_iff

-- Section 2.1 and Proposition 4.10. Trace averaging and nonvanishing.
#check CatLib.FrobeniusPairing.leftProduct
#check CatLib.FrobeniusPairing.product_trace
#check CatLib.FrobeniusPairing.average
#check CatLib.FrobeniusPairing.average_left
#check CatLib.FrobeniusPairing.average_right
#check CatLib.FrobeniusPairing.average_trace
#check CatLib.FrobeniusPairing.average_scalar
#check CatLib.FrobeniusPairing.simple_dimension
#check CatLib.FrobeniusPairing.free_trace
#check CatLib.FrobeniusPairing.lift_counit
#check CatLib.FrobeniusPairing.project
#check CatLib.FrobeniusPairing.project_trace
#check CatLib.FrobeniusPairing.module_dimension

-- Proposition 4.10 in the internal-end presentation.
#check CatLib.FrobeniusPairing.radical_right
#check CatLib.FrobeniusPairing.radical_left
#check CatLib.FrobeniusPairing.mono_of_simple
#check CatLib.FrobeniusPairing.nondegenerate_of_dimension
#check CatLib.ModuleInternalHom.Spherical.hom_sum
#check CatLib.ModuleInternalHom.Spherical.end_ne_zero
#check CatLib.ModuleInternalHom.faithful_of_nonzero
#check CatLib.ModuleInternalHom.reconstructionFromNonzero
#check CatLib.Bimodule.simple_of_modules
#check CatLib.Bimodule.nondegenerate_end
#check CatLib.Bimodule.nondegenerate_representative

-- Proposition 2.7(ii) with the spherical dimension and normalization.
#check CatLib.FusionCenter.drinfeldDimension_reverse_algebra
#check CatLib.FullCenter.drinfeld_trace
#check CatLib.FullCenter.dimension_ne_zero
#check CatLib.FullCenter.nondegenerate
#check CatLib.FullCenter.categorical_dimension
#check CatLib.FullCenter.normalized_special

-- Proposition 2.7(i) by decomposition of the regular bimodule.
#check CatLib.AlgebraFactor.trace
#check CatLib.AlgebraFactor.transpose
#check CatLib.AlgebraFactor.transpose_proj
#check CatLib.AlgebraFactor.nondegenerate
#check CatLib.AlgebraFactor.center
#check CatLib.AlgebraFactor.center_total
#check CatLib.AlgebraFactor.center_orthogonal
#check CatLib.AlgebraFactor.assemble
#check CatLib.AlgebraFactor.multiplicity
#check CatLib.AlgebraFactor.dimension
#check CatLib.Bimodule.AlgebraQuotient.simple
#check CatLib.Bimodule.simple_factors
#check CatLib.FullCenter.vacuum_pos_iff
#check CatLib.FullCenter.factors
#check CatLib.FullCenter.zero_exception

-- Lemma 4.2 and Proposition 4.10(i) on the relative product.
#check CatLib.RightModules.uncurry_action
#check CatLib.FrobeniusPairing.averageHom_pre
#check CatLib.FrobeniusPairing.averageHom_post
#check CatLib.FrobeniusPairing.averageHom_fixed
#check CatLib.FrobeniusPairing.averageHom_adjoint
#check CatLib.FrobeniusPairing.MatrixEnd.uncurry
#check CatLib.FrobeniusPairing.MatrixEnd.projected
#check CatLib.FrobeniusPairing.MatrixEnd.split
#check CatLib.FrobeniusPairing.MatrixEnd.unit
#check CatLib.FrobeniusPairing.MatrixEnd.mul
#check CatLib.FrobeniusPairing.MatrixEnd.identity_formula
#check CatLib.FrobeniusPairing.MatrixEnd.product_formula
#check CatLib.FrobeniusPairing.MatrixEnd.transpose_trace
#check CatLib.FrobeniusPairing.MatrixEnd.adjoint_projection
#check CatLib.FrobeniusPairing.MatrixEnd.balanced_iff
#check CatLib.FrobeniusPairing.MatrixEnd.projector
#check CatLib.FrobeniusPairing.MatrixEnd.balanced
#check CatLib.FrobeniusPairing.MatrixEnd.comparison
#check CatLib.FrobeniusPairing.MatrixEnd.comparison_π
#check CatLib.FrobeniusPairing.MatrixEnd.haploid_iff
#check CatLib.FrobeniusPairing.MatrixEnd.relativeRep
#check CatLib.FrobeniusPairing.MatrixEnd.relative_proj
#check CatLib.FrobeniusPairing.MatrixEnd.formulas
#check CatLib.Bimodule.nondegenerate_of_rep
#check CatLib.Bimodule.nondegenerate_relative

-- The specified left module, with no internal-Hom data supplied.
#check CatLib.FrobeniusPairing.LeftEnd.cap
#check CatLib.FrobeniusPairing.LeftEnd.action
#check CatLib.FrobeniusPairing.LeftEnd.lower_balanced
#check CatLib.FrobeniusPairing.LeftEnd.raise_balanced
#check CatLib.FrobeniusPairing.LeftEnd.split
#check CatLib.FrobeniusPairing.LeftEnd.balanced
#check CatLib.FrobeniusPairing.LeftEnd.factor
#check CatLib.FrobeniusPairing.LeftEnd.comparison
#check CatLib.FrobeniusPairing.LeftEnd.comparison_π
#check CatLib.FrobeniusPairing.LeftEnd.projection
#check CatLib.FrobeniusPairing.LeftEnd.projector
#check CatLib.FrobeniusPairing.LeftEnd.unit
#check CatLib.FrobeniusPairing.LeftEnd.mul
#check CatLib.FrobeniusPairing.LeftEnd.linear_iff
#check CatLib.FrobeniusPairing.LeftEnd.dualEnd
#check CatLib.FrobeniusPairing.LeftEnd.simple_iff
#check CatLib.FrobeniusPairing.LeftEnd.representation
#check CatLib.FrobeniusPairing.LeftEnd.quotient
#check CatLib.FrobeniusPairing.LeftEnd.algebra
#check CatLib.FrobeniusPairing.LeftEnd.formulas
#check CatLib.Bimodule.left_representative
