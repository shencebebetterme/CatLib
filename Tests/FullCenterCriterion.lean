/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 04:58:55 +08:00
-/
module

import CatLib.FusionCategory.Center.MoritaLeftCenter
import CatLib.TensorCategory.Center.FiniteFullCenter
import CatLib.TensorCategory.Module.TraceForm.Isomorphism
import CatLib.TensorCategory.Module.TraceForm.Reflection
import CatLib.TensorCategory.Module.TraceForm.SimpleModule
import CatLib.FusionCategory.Center.NondegenerateRepresentative
import CatLib.FusionCategory.Center.FullCenterDimension
import CatLib.FusionCategory.Center.FullCenterFactors
import CatLib.FusionCategory.Morita.RelativeEndFormula
import CatLib.FusionCategory.Morita.LeftEnd

/-! # Morita classes of algebras in modular tensor categories

Liang Kong and Ingo Runkel, [arXiv:0708.1897](https://arxiv.org/abs/0708.1897).
-/

open CatLib FusionCenter

-- Theorem 1.1. The relative tensor products in AlgebraMoritaEquivalent
-- have the regular bimodules as their values.
#print axioms AlgebraMoritaEquivalent
#print axioms algebraMoritaEquivalent_iff
#print axioms FullCenter.morita_iff_leftCenter
#print axioms FullCenter.morita_iff_fullCenter
#print axioms FullCenter.morita_iff
#print axioms FullCenter.morita_iff_underlying

-- Definitions 2.4 and 2.6. The left center by its universal property.
#print axioms IsLeftCenter
#print axioms IsLeftCenter.unique
#print axioms FullCenter.left_iff
#print axioms FullCenter.isLeftCenter
#print axioms FusionCenter.augmentation
#print axioms doubledAlgebra
#print axioms doubledMap_hom
#print axioms doubledIso
#print axioms doubledIso_counit
#print axioms doubled_bijective
#print axioms doubled_leftCenter
#print axioms FullCenter.leftCenter_iso

-- Proposition 2.7(ii), haploidity and Frobenius–Perron dimensions.
#print axioms Bimodule.simple_modules
#print axioms FullCenter.lagrangian_of_simple
#print axioms FullCenter.fpDim_of_simple

-- Section 3. Morita invariance.
#print axioms FullCenter.moritaAlgebraIso
#print axioms FullCenter.algebraIso_of_morita

-- Proposition 4.3. Present the product by its projections.
#print axioms FullCenter.componentHom
#print axioms FullCenter.component_eval
#print axioms halfBraidingOfSubobject
#print axioms central_kernel
#print axioms FullCenter.stable_component
#print axioms FullCenter.joint_mono
#print axioms FullCenter.joint_isIso
#print axioms FullCenter.inclusion_component
#print axioms FullCenter.inclusion_other
#print axioms FullCenter.sum_projections
#print axioms FullCenter.block

-- Proposition 4.10(ii) and reconstruction in §4.
#print axioms Bimodule.simple_of_haploid
#print axioms Bimodule.haploid_representative
#print axioms AlgebraBlock.factors
#print axioms AlgebraBlock.iso_of_overlap
#print axioms FullCenter.exists_component
#print axioms FullCenter.reconstruct
#print axioms FullCenter.moduleEquivalence_of_underlyingIso
#print axioms FullCenter.morita_of_underlyingIso

-- Extension of the full center criterion to finite tensor categories.
#print axioms FullCenter.adjointAlgebra_iso
#print axioms FullCenter.indecomposable_of_simple
#print axioms FullCenter.finite_morita_of_underlyingIso
#print axioms FullCenter.finite_morita_iff
#print axioms FullCenter.finite_morita_iff_underlying
#print axioms FullCenter.ofFinite
#print axioms FullCenter.finite_morita_iff_fullCenter

-- Lemma 2.3. The regular trace and the canonical symmetric Frobenius structure.
#print axioms CatLib.FrobeniusPairing.Symmetric
#print axioms CatLib.FrobeniusPairing.matrix_symmetric
#print axioms CatLib.FrobeniusPairing.regularTrace
#print axioms CatLib.FrobeniusPairing.trace_unit
#print axioms CatLib.FrobeniusPairing.trace_matrix
#print axioms CatLib.FrobeniusPairing.trace_transpose
#print axioms CatLib.FrobeniusPairing.trace_symmetric
#print axioms CatLib.FrobeniusPairing.pairing_iso
#print axioms CatLib.FrobeniusPairing.comul_action
#print axioms CatLib.FrobeniusPairing.trace_window
#print axioms CatLib.FrobeniusPairing.normalized_iff
#print axioms CatLib.FrobeniusPairing.nondegenerate_of_normalized
#print axioms CatLib.FrobeniusPairing.Nondegenerate
#print axioms CatLib.FrobeniusPairing.traceIso
#print axioms CatLib.FrobeniusPairing.canonical
#print axioms CatLib.FrobeniusPairing.canonical_frobenius
#print axioms CatLib.FrobeniusPairing.canonical_normalized
#print axioms CatLib.FrobeniusPairing.canonical_comul
#print axioms CatLib.FrobeniusPairing.canonical_counit
#print axioms CatLib.FrobeniusPairing.separable
#print axioms CatLib.FrobeniusPairing.nondegenerate_iff
#print axioms CatLib.FrobeniusPairing.canonical_dimension
#print axioms CatLib.FrobeniusPairing.special
#print axioms CatLib.FrobeniusPairing.trace_natural
#print axioms CatLib.FrobeniusPairing.transpose_natural
#print axioms CatLib.FrobeniusPairing.nondegenerate_iff_iso
#print axioms CatLib.FrobeniusPairing.canonical_iso

-- Equation (1.1) and its reflection.
#print axioms CatLib.FrobeniusPairing.rightTrace
#print axioms CatLib.FrobeniusPairing.right_symmetric
#print axioms CatLib.FrobeniusPairing.comul_right
#print axioms CatLib.FrobeniusPairing.reflection
#print axioms CatLib.FrobeniusPairing.right_eq
#print axioms CatLib.FrobeniusPairing.reflected_iff

-- Section 2.1 and Proposition 4.10. Trace averaging and nonvanishing.
#print axioms CatLib.FrobeniusPairing.leftProduct
#print axioms CatLib.FrobeniusPairing.product_trace
#print axioms CatLib.FrobeniusPairing.average
#print axioms CatLib.FrobeniusPairing.average_left
#print axioms CatLib.FrobeniusPairing.average_right
#print axioms CatLib.FrobeniusPairing.average_trace
#print axioms CatLib.FrobeniusPairing.average_scalar
#print axioms CatLib.FrobeniusPairing.simple_dimension
#print axioms CatLib.FrobeniusPairing.free_trace
#print axioms CatLib.FrobeniusPairing.lift_counit
#print axioms CatLib.FrobeniusPairing.project
#print axioms CatLib.FrobeniusPairing.project_trace
#print axioms CatLib.FrobeniusPairing.module_dimension

-- Proposition 4.10 in the internal-end presentation.
#print axioms CatLib.FrobeniusPairing.radical_right
#print axioms CatLib.FrobeniusPairing.radical_left
#print axioms CatLib.FrobeniusPairing.mono_of_simple
#print axioms CatLib.FrobeniusPairing.nondegenerate_of_dimension
#print axioms CatLib.ModuleInternalHom.Spherical.hom_sum
#print axioms CatLib.ModuleInternalHom.Spherical.end_ne_zero
#print axioms CatLib.ModuleInternalHom.faithful_of_nonzero
#print axioms CatLib.ModuleInternalHom.reconstructionFromNonzero
#print axioms CatLib.Bimodule.simple_of_modules
#print axioms CatLib.Bimodule.nondegenerate_end
#print axioms CatLib.Bimodule.nondegenerate_representative

-- Proposition 2.7(ii) with the spherical dimension and normalization.
#print axioms CatLib.FusionCenter.drinfeldDimension_reverse_algebra
#print axioms CatLib.FullCenter.drinfeld_trace
#print axioms CatLib.FullCenter.dimension_ne_zero
#print axioms CatLib.FullCenter.nondegenerate
#print axioms CatLib.FullCenter.categorical_dimension
#print axioms CatLib.FullCenter.normalized_special

-- Proposition 2.7(i) by decomposition of the regular bimodule.
#print axioms CatLib.AlgebraFactor.trace
#print axioms CatLib.AlgebraFactor.transpose
#print axioms CatLib.AlgebraFactor.transpose_proj
#print axioms CatLib.AlgebraFactor.nondegenerate
#print axioms CatLib.AlgebraFactor.center
#print axioms CatLib.AlgebraFactor.center_total
#print axioms CatLib.AlgebraFactor.center_orthogonal
#print axioms CatLib.AlgebraFactor.assemble
#print axioms CatLib.AlgebraFactor.multiplicity
#print axioms CatLib.AlgebraFactor.dimension
#print axioms CatLib.Bimodule.AlgebraQuotient.simple
#print axioms CatLib.Bimodule.simple_factors
#print axioms CatLib.FullCenter.vacuum_pos_iff
#print axioms CatLib.FullCenter.factors
#print axioms CatLib.FullCenter.zero_exception

-- Lemma 4.2 and Proposition 4.10(i) on the relative product.
#print axioms CatLib.RightModules.uncurry_action
#print axioms CatLib.FrobeniusPairing.averageHom_pre
#print axioms CatLib.FrobeniusPairing.averageHom_post
#print axioms CatLib.FrobeniusPairing.averageHom_fixed
#print axioms CatLib.FrobeniusPairing.averageHom_adjoint
#print axioms CatLib.FrobeniusPairing.MatrixEnd.uncurry
#print axioms CatLib.FrobeniusPairing.MatrixEnd.projected
#print axioms CatLib.FrobeniusPairing.MatrixEnd.split
#print axioms CatLib.FrobeniusPairing.MatrixEnd.unit
#print axioms CatLib.FrobeniusPairing.MatrixEnd.mul
#print axioms CatLib.FrobeniusPairing.MatrixEnd.identity_formula
#print axioms CatLib.FrobeniusPairing.MatrixEnd.product_formula
#print axioms CatLib.FrobeniusPairing.MatrixEnd.transpose_trace
#print axioms CatLib.FrobeniusPairing.MatrixEnd.adjoint_projection
#print axioms CatLib.FrobeniusPairing.MatrixEnd.balanced_iff
#print axioms CatLib.FrobeniusPairing.MatrixEnd.projector
#print axioms CatLib.FrobeniusPairing.MatrixEnd.balanced
#print axioms CatLib.FrobeniusPairing.MatrixEnd.comparison
#print axioms CatLib.FrobeniusPairing.MatrixEnd.comparison_π
#print axioms CatLib.FrobeniusPairing.MatrixEnd.haploid_iff
#print axioms CatLib.FrobeniusPairing.MatrixEnd.relativeRep
#print axioms CatLib.FrobeniusPairing.MatrixEnd.relative_proj
#print axioms CatLib.FrobeniusPairing.MatrixEnd.formulas
#print axioms CatLib.Bimodule.nondegenerate_of_rep
#print axioms CatLib.Bimodule.nondegenerate_relative

-- The specified left module, with no internal-Hom data supplied.
#print axioms CatLib.FrobeniusPairing.LeftEnd.cap
#print axioms CatLib.FrobeniusPairing.LeftEnd.action
#print axioms CatLib.FrobeniusPairing.LeftEnd.lower_balanced
#print axioms CatLib.FrobeniusPairing.LeftEnd.raise_balanced
#print axioms CatLib.FrobeniusPairing.LeftEnd.split
#print axioms CatLib.FrobeniusPairing.LeftEnd.balanced
#print axioms CatLib.FrobeniusPairing.LeftEnd.factor
#print axioms CatLib.FrobeniusPairing.LeftEnd.comparison
#print axioms CatLib.FrobeniusPairing.LeftEnd.comparison_π
#print axioms CatLib.FrobeniusPairing.LeftEnd.projection
#print axioms CatLib.FrobeniusPairing.LeftEnd.projector
#print axioms CatLib.FrobeniusPairing.LeftEnd.unit
#print axioms CatLib.FrobeniusPairing.LeftEnd.mul
#print axioms CatLib.FrobeniusPairing.LeftEnd.linear_iff
#print axioms CatLib.FrobeniusPairing.LeftEnd.dualEnd
#print axioms CatLib.FrobeniusPairing.LeftEnd.simple_iff
#print axioms CatLib.FrobeniusPairing.LeftEnd.representation
#print axioms CatLib.FrobeniusPairing.LeftEnd.quotient
#print axioms CatLib.FrobeniusPairing.LeftEnd.algebra
#print axioms CatLib.FrobeniusPairing.LeftEnd.formulas
#print axioms CatLib.Bimodule.left_representative
