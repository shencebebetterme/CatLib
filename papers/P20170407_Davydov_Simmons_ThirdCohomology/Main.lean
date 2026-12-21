/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 02:57:54 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.FreeLineQuotient
public import CatLib.Models.GradedVec.Twist.ExtensionSequence
public import CatLib.GroupTheory.SelfDualCriterion
public import papers.P20170407_Davydov_Simmons_ThirdCohomology.Formula24
public import CatLib.GroupTheory.LagrangianExtension.Additive
public import CatLib.GroupTheory.LagrangianExtension.Counterexample
public import CatLib.GroupTheory.LagrangianExtension.MarkedCokernel
public import CatLib.GroupTheory.LagrangianExtension.Natural
public import CatLib.GroupTheory.LagrangianExtension.TateSequence
public import CatLib.FusionCategory.Pointed.Marked.Representations
public import CatLib.FusionCategory.Pointed.Marked.Multiplication

/-! # Third Cohomology and Fusion Categories

Alexei Davydov and Darren Simmons, [arXiv:1704.02401v2](https://arxiv.org/abs/1704.02401v2).
-/

open CatLib

-- Proposition 2.2.1 and equation (7).
#check FusionCenter.invertible_iff
#check CentralLine
#check CentralLine.obj
#check CentralLine.acts
#check CentralLine.invertible
#check CentralLine.eq_of_iso
#check CentralLine.exists_of_invertible
#check CentralLine.mulEquiv
#check CentralLine.z_mul
#check CentralLine.c_mul

-- Remark 2.2.2 and Corollary 2.2.3.
#check CentralLine.degree
#check CentralLine.mem_range
#check CentralLine.kernelEquiv
#check CentralLine.card_units
#check CentralLine.card_units_mul_index
#check IsSoft
#check CentralLine.full_range_iff
#check CentralLine.pointed_iff

-- Lemma 2.2.4 and Theorem 2.2.5 in the twisted-center presentation.
#check alternatingForms
#check alt₃_formula
#check IsAssociatorCocycle.soft_iff
#check IsAssociatorCocycle.alternating_congr
#check ScalarH3.alternation
#check ScalarH3.alternation_class
#check ScalarH3.mem_soft
#check ScalarH3.exists_lift
#check ScalarH3.alternation_surjective
#check ScalarH3.mem_soft_iff_pointed
#check ScalarH3.quotientEquiv

-- Section 3.1. Self-crossing, quadratic forms and the trace theorem.
#check AbelianThreeCocycle.Laws.preMetricForm
#check AbelianThreeCocycle.traceEquiv
#check AbelianThreeCocycle.braided_equivalent_iff_isometry
#check CentralLine.self_scalar

-- Section 3.2. The kernel is marked by the dual of B.
#check LagrangianExtension
#check LagrangianExtension.Equivalent
#check LagrangianExtension.card_ker
#check LagrangianExtension.kernelEquiv
#check LagrangianExtension.mark
#check LagrangianExtension.mark_injective
#check LagrangianExtension.mark_range
#check LagrangianExtension.mark_value
#check LagrangianExtension.mem_fiber_iff
#check LagrangianExtension.contraction_kernel
#check CentralLine.combine_mul
#check CentralLine.combine_surjective
#check LagrangianExtension.contraction

-- Corollary 3.2.3. The two constructions are inverse on marked classes.
#check CentralLine.metric
#check CentralLine.extension
#check CentralLine.realizes
#check LagrangianExtension.exists_twist
#check LagrangianExtension.invariant_eq
#check LagrangianExtension.equivalent_extension
#check LagrangianExtension.invariant_iff
#check LagrangianExtension.softEquiv
#check LagrangianExtension.exact_sequence
#check LagrangianExtension.braided_center

-- Sections 3.3–3.4. Self-duality, the split kernel and the obstruction.
#check SectionPairing
#check SectionPairing.symmetrize
#check SelfDualExt.IsSelfDual
#check SelfDualExt.criterion
#check SelfDualExt.represented
#check LagrangianExtension.ordinary_eq_iff
#check LagrangianExtension.ordinary_one_iff
#check LagrangianExtension.ordinary_product
#check LagrangianExtension.forget
#check AbelianThreeCocycle.Laws.sectionHom
#check LagrangianExtension.split_iff_braiding
#check AbelianThreeCocycle.forgetBraiding_one_iff
#check LagrangianExtension.kernelIso
#check square_root_character
#check SectionPairing.refinement
#check SectionPairing.quadratic_refinement
#check SelfDualExt.obstruction_apply
#check SelfDualExt.obstruction_surjective
#check SectionPairing.realize
#check LagrangianExtension.obstruction_ordinary
#check LagrangianExtension.range_forget
#check LagrangianExtension.extension_sequence

-- Appendix A. Cochain descent along an isotropic subgroup.
#check AbelianThreeCocycle.Representatives.adapted
#check AbelianThreeCocycle.QuotientTwist
#check AbelianThreeCocycle.QuotientTwist.exists_of_isotropic
#check AbelianThreeCocycle.QuotientTwist.soft
#check AbelianThreeCocycle.QuotientTwist.descend_gauge
#check AbelianThreeCocycle.QuotientTwist.unique

-- Theorem A.1.4. Test (24) on a split metric extension, then use the corrected formula.
#check DavydovSimmons.exampleExtension
#check DavydovSimmons.section_spec
#check DavydovSimmons.section_one
#check DavydovSimmons.laws
#check DavydovSimmons.normalized
#check DavydovSimmons.sign
#check DavydovSimmons.crossing_units
#check DavydovSimmons.printed_hexagons
#check DavydovSimmons.trivial_on_kernel
#check DavydovSimmons.pentagon_values
#check DavydovSimmons.not_cocycle
#check AbelianThreeCocycle.QuotientTwist.Multiplication
#check AbelianThreeCocycle.QuotientTwist.exists_gauge
#check AbelianThreeCocycle.QuotientTwist.sectionFormula
#check AbelianThreeCocycle.QuotientTwist.formula_class
#check AbelianThreeCocycle.QuotientTwist.formula_cocycle

-- The quotient tensor category, with both relative tensor product conventions.
#check AbelianThreeCocycle.central_labels
#check AbelianThreeCocycle.quotient_of_labels
#check AbelianThreeCocycle.central_quotient
#check AbelianThreeCocycle.central_formula
#check AbelianThreeCocycle.induced_labels
#check AbelianThreeCocycle.rightModules_formula
#check AbelianThreeCocycle.rightModules_negative_formula

-- Example B.1.3, additivity.
#check SwapCohomology.H
#check SwapCohomology.induced_comp
#check SwapCohomology.induced_add

-- Example B.1.3, cyclic values and failure of naturality.
#check SwapCohomology.cyclic
#check SwapCohomology.diagonal_counterexample
#check SwapCohomology.inclusion_zero
#check SwapCohomology.reduction_zero
#check SwapCohomology.no_natural_torsion
#check SwapCohomology.no_natural_modTwo

-- The natural cokernel and the failure of Lemma 3.4.6.
#check SelfDualExt.restrictFactor
#check SelfDualExt.restrict
#check SelfDualExt.restrict_apply
#check SelfDualExt.restrict_comp
#check SelfDualExt.restrict_id
#check SelfDualExt.obstruction_natural
#check SelfDualExt.signEquiv
#check SelfDualExt.sign_natural
#check SelfDualExt.tate
#check SelfDualExt.tate_natural
#check SelfDualExt.tate_surjective
#check LagrangianExtension.cokerEquiv
#check LagrangianExtension.coker_natural
#check LagrangianExtension.tate_exact
#check LagrangianExtension.markedEquiv
#check LagrangianExtension.marked_natural
#check LagrangianExtension.coker_counterexample

-- Section 3.4, base change for metric extensions.
#check ScalarH3.precomp
#check ScalarH3.softMap
#check LagrangianExtension.baseChange
#check LagrangianExtension.baseChange_eq
#check LagrangianExtension.baseChange_lines
#check LagrangianExtension.fromForms_natural
#check LagrangianExtension.ordinary_of_paired_sections
#check LagrangianExtension.forget_natural

-- Theorem 3.4.7, naturality of the kernel and pointwise exactness.
#check AdditiveInvariant.decompose
#check AdditiveInvariant.compare_natural
#check SwapCohomology.generator_tensor
#check SwapCohomology.generator_map
#check QuadraticSign.diagonal_of_sign
#check QuadraticSign.realize
#check QuadraticSign.sign_map
#check SelfDualExt.pointwise
#check SelfDualExt.cyclicSwap_map
#check LagrangianExtension.onKernel_rep
#check LagrangianExtension.onKernel_mul
#check LagrangianExtension.signCoordinates
#check LagrangianExtension.signCoordinates_rep
#check LagrangianExtension.cyclicKernel_natural
#check LagrangianExtension.kernelSwap
#check LagrangianExtension.kernelSwap_natural
#check LagrangianExtension.includeSwap
#check LagrangianExtension.includeSwap_natural
#check LagrangianExtension.projectSwap
#check LagrangianExtension.swap_exact

-- Theorem 2.2.5, marked pointed extensions with the metric contraction law.
#check LagrangianExtension.projection_value
#check LagrangianExtension.fromMark
#check LagrangianExtension.fromMark_mark
#check LagrangianExtension.equivalent_iff_marks
#check PointedBraidedFusion.units
#check PointedBraidedFusion.units_injective
#check PointedBraidedFusion.units_full
#check PointedBraidedFusion.q_map
#check PointedBraidedFusion.full_of_injective
#check PointedBraidedFusion.exists_embedding
#check PointedBraidedFusion.exists_equivalence
#check PointedBraidedFusion.over_iff
#check PointedBraidedFusion.centralizes_units
#check PointedBraidedFusion.metric_iff
#check PointedBraidedFusion.Base
#check PointedBraidedFusion.Base.dimension_iff
#check PointedBraidedFusion.Base.Extension
#check PointedBraidedFusion.Base.Extension.equivalent_iff
#check PointedBraidedFusion.Base.Extension.presentation
#check PointedBraidedFusion.Base.realize
#check PointedBraidedFusion.Base.Presents.compare
#check PointedBraidedFusion.Base.Components
#check PointedBraidedFusion.Base.metricIso
#check PointedBraidedFusion.Base.softIso
#check PointedBraidedFusion.Base.exact_sequence
#check PointedBraidedFusion.characterEquiv
#check PointedBraidedFusion.self_character
#check PointedBraidedFusion.repBase
#check PointedBraidedFusion.rep_exact

-- The marked product from free induction on the Deligne product.
#check PointedBraiding.raw_map
#check PointedBraiding.recognize
#check PointedBraiding.orthogonal_metric
#check Witt.Product.pairValue
#check PointedBraidedFusion.subgroup_embedding
#check PointedBraidedFusion.centralizes_images
#check PointedBraidedFusion.Base.pair_labels
#check PointedBraidedFusion.Base.exists_anti
#check PointedBraidedFusion.Base.marked_contraction
#check PointedBraidedFusion.Base.fiber_embedding
#check PointedBraidedFusion.Base.first_pair
#check PointedBraidedFusion.Base.free_marks
#check PointedBraidedFusion.Base.Represents
#check PointedBraidedFusion.Base.represents_of_labels
#check PointedBraidedFusion.Base.Induces
#check PointedBraidedFusion.Base.condensation
#check PointedBraidedFusion.function_dimension
#check PointedBraidedFusion.rep_condensation
#check PointedBraidedFusion.rep_product
