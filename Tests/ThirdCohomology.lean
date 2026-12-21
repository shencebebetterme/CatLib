/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 02:57:56 +08:00
-/
import CatLib.Models.GradedVec.Twist.FreeLineQuotient
import CatLib.Models.GradedVec.Twist.ExtensionSequence
import CatLib.GroupTheory.SelfDualCriterion
import papers.P20170407_Davydov_Simmons_ThirdCohomology.Formula24
import CatLib.GroupTheory.LagrangianExtension.Additive
import CatLib.GroupTheory.LagrangianExtension.Counterexample
import CatLib.GroupTheory.LagrangianExtension.MarkedCokernel
import CatLib.GroupTheory.LagrangianExtension.Natural
import CatLib.GroupTheory.LagrangianExtension.TateSequence
import CatLib.FusionCategory.Pointed.Marked.Representations
import CatLib.FusionCategory.Pointed.Marked.Multiplication

/-! # Soft cohomology and Lagrangian extensions -/

open CatLib

-- Proposition 2.2.1 and equation (7).
#print axioms FusionCenter.invertible_iff
#print axioms CentralLine
#print axioms CentralLine.obj
#print axioms CentralLine.acts
#print axioms CentralLine.invertible
#print axioms CentralLine.eq_of_iso
#print axioms CentralLine.exists_of_invertible
#print axioms CentralLine.mulEquiv
#print axioms CentralLine.z_mul
#print axioms CentralLine.c_mul

-- Remark 2.2.2 and Corollary 2.2.3.
#print axioms CentralLine.degree
#print axioms CentralLine.mem_range
#print axioms CentralLine.kernelEquiv
#print axioms CentralLine.card_units
#print axioms CentralLine.card_units_mul_index
#print axioms IsSoft
#print axioms CentralLine.full_range_iff
#print axioms CentralLine.pointed_iff

-- Lemma 2.2.4 and Theorem 2.2.5 in the twisted-center presentation.
#print axioms alternatingForms
#print axioms alt₃_formula
#print axioms IsAssociatorCocycle.soft_iff
#print axioms IsAssociatorCocycle.alternating_congr
#print axioms ScalarH3.alternation
#print axioms ScalarH3.alternation_class
#print axioms ScalarH3.mem_soft
#print axioms ScalarH3.exists_lift
#print axioms ScalarH3.alternation_surjective
#print axioms ScalarH3.mem_soft_iff_pointed
#print axioms ScalarH3.quotientEquiv

-- Section 3.1. Self-crossing, quadratic forms and the trace theorem.
#print axioms AbelianThreeCocycle.Laws.preMetricForm
#print axioms AbelianThreeCocycle.traceEquiv
#print axioms AbelianThreeCocycle.braided_equivalent_iff_isometry
#print axioms CentralLine.self_scalar

-- Section 3.2. The kernel is marked by the dual of B.
#print axioms LagrangianExtension
#print axioms LagrangianExtension.Equivalent
#print axioms LagrangianExtension.card_ker
#print axioms LagrangianExtension.kernelEquiv
#print axioms LagrangianExtension.mark
#print axioms LagrangianExtension.mark_injective
#print axioms LagrangianExtension.mark_range
#print axioms LagrangianExtension.mark_value
#print axioms LagrangianExtension.mem_fiber_iff
#print axioms LagrangianExtension.contraction_kernel
#print axioms CentralLine.combine_mul
#print axioms CentralLine.combine_surjective
#print axioms LagrangianExtension.contraction

-- Corollary 3.2.3. The two constructions are inverse on marked classes.
#print axioms CentralLine.metric
#print axioms CentralLine.extension
#print axioms CentralLine.realizes
#print axioms LagrangianExtension.exists_twist
#print axioms LagrangianExtension.invariant_eq
#print axioms LagrangianExtension.equivalent_extension
#print axioms LagrangianExtension.invariant_iff
#print axioms LagrangianExtension.softEquiv
#print axioms LagrangianExtension.exact_sequence
#print axioms LagrangianExtension.braided_center

-- Sections 3.3–3.4. Self-duality, the split kernel and the obstruction.
#print axioms SectionPairing
#print axioms SectionPairing.symmetrize
#print axioms SelfDualExt.IsSelfDual
#print axioms SelfDualExt.criterion
#print axioms SelfDualExt.represented
#print axioms LagrangianExtension.ordinary_eq_iff
#print axioms LagrangianExtension.ordinary_one_iff
#print axioms LagrangianExtension.ordinary_product
#print axioms LagrangianExtension.forget
#print axioms AbelianThreeCocycle.Laws.sectionHom
#print axioms LagrangianExtension.split_iff_braiding
#print axioms AbelianThreeCocycle.forgetBraiding_one_iff
#print axioms LagrangianExtension.kernelIso
#print axioms square_root_character
#print axioms SectionPairing.refinement
#print axioms SectionPairing.quadratic_refinement
#print axioms SelfDualExt.obstruction_apply
#print axioms SelfDualExt.obstruction_surjective
#print axioms SectionPairing.realize
#print axioms LagrangianExtension.obstruction_ordinary
#print axioms LagrangianExtension.range_forget
#print axioms LagrangianExtension.extension_sequence

-- Appendix A. Cochain descent along an isotropic subgroup.
#print axioms AbelianThreeCocycle.Representatives.adapted
#print axioms AbelianThreeCocycle.QuotientTwist
#print axioms AbelianThreeCocycle.QuotientTwist.exists_of_isotropic
#print axioms AbelianThreeCocycle.QuotientTwist.soft
#print axioms AbelianThreeCocycle.QuotientTwist.descend_gauge
#print axioms AbelianThreeCocycle.QuotientTwist.unique

-- Theorem A.1.4. Test (24) on a split metric extension, then use the corrected formula.
#print axioms DavydovSimmons.exampleExtension
#print axioms DavydovSimmons.section_spec
#print axioms DavydovSimmons.section_one
#print axioms DavydovSimmons.laws
#print axioms DavydovSimmons.normalized
#print axioms DavydovSimmons.sign
#print axioms DavydovSimmons.crossing_units
#print axioms DavydovSimmons.printed_hexagons
#print axioms DavydovSimmons.trivial_on_kernel
#print axioms DavydovSimmons.pentagon_values
#print axioms DavydovSimmons.not_cocycle
#print axioms AbelianThreeCocycle.QuotientTwist.Multiplication
#print axioms AbelianThreeCocycle.QuotientTwist.exists_gauge
#print axioms AbelianThreeCocycle.QuotientTwist.sectionFormula
#print axioms AbelianThreeCocycle.QuotientTwist.formula_class
#print axioms AbelianThreeCocycle.QuotientTwist.formula_cocycle

-- The quotient tensor category, with both relative tensor product conventions.
#print axioms AbelianThreeCocycle.central_labels
#print axioms AbelianThreeCocycle.quotient_of_labels
#print axioms AbelianThreeCocycle.central_quotient
#print axioms AbelianThreeCocycle.central_formula
#print axioms AbelianThreeCocycle.induced_labels
#print axioms AbelianThreeCocycle.rightModules_formula
#print axioms AbelianThreeCocycle.rightModules_negative_formula

-- Example B.1.3, additivity.
#print axioms SwapCohomology.H
#print axioms SwapCohomology.induced_comp
#print axioms SwapCohomology.induced_add

-- Example B.1.3, cyclic values and failure of naturality.
#print axioms SwapCohomology.cyclic
#print axioms SwapCohomology.diagonal_counterexample
#print axioms SwapCohomology.inclusion_zero
#print axioms SwapCohomology.reduction_zero
#print axioms SwapCohomology.no_natural_torsion
#print axioms SwapCohomology.no_natural_modTwo

-- The natural cokernel and the failure of Lemma 3.4.6.
#print axioms SelfDualExt.restrictFactor
#print axioms SelfDualExt.restrict
#print axioms SelfDualExt.restrict_apply
#print axioms SelfDualExt.restrict_comp
#print axioms SelfDualExt.restrict_id
#print axioms SelfDualExt.obstruction_natural
#print axioms SelfDualExt.signEquiv
#print axioms SelfDualExt.sign_natural
#print axioms SelfDualExt.tate
#print axioms SelfDualExt.tate_natural
#print axioms SelfDualExt.tate_surjective
#print axioms LagrangianExtension.cokerEquiv
#print axioms LagrangianExtension.coker_natural
#print axioms LagrangianExtension.tate_exact
#print axioms LagrangianExtension.markedEquiv
#print axioms LagrangianExtension.marked_natural
#print axioms LagrangianExtension.coker_counterexample

-- Section 3.4, base change for metric extensions.
#print axioms ScalarH3.precomp
#print axioms ScalarH3.softMap
#print axioms LagrangianExtension.baseChange
#print axioms LagrangianExtension.baseChange_eq
#print axioms LagrangianExtension.baseChange_lines
#print axioms LagrangianExtension.fromForms_natural
#print axioms LagrangianExtension.ordinary_of_paired_sections
#print axioms LagrangianExtension.forget_natural

-- Theorem 3.4.7, naturality of the kernel and pointwise exactness.
#print axioms AdditiveInvariant.decompose
#print axioms AdditiveInvariant.compare_natural
#print axioms SwapCohomology.generator_tensor
#print axioms SwapCohomology.generator_map
#print axioms QuadraticSign.diagonal_of_sign
#print axioms QuadraticSign.realize
#print axioms QuadraticSign.sign_map
#print axioms SelfDualExt.pointwise
#print axioms SelfDualExt.cyclicSwap_map
#print axioms LagrangianExtension.onKernel_rep
#print axioms LagrangianExtension.onKernel_mul
#print axioms LagrangianExtension.signCoordinates
#print axioms LagrangianExtension.signCoordinates_rep
#print axioms LagrangianExtension.cyclicKernel_natural
#print axioms LagrangianExtension.kernelSwap
#print axioms LagrangianExtension.kernelSwap_natural
#print axioms LagrangianExtension.includeSwap
#print axioms LagrangianExtension.includeSwap_natural
#print axioms LagrangianExtension.projectSwap
#print axioms LagrangianExtension.swap_exact

-- Theorem 2.2.5, marked pointed extensions with the metric contraction law.
#print axioms LagrangianExtension.projection_value
#print axioms LagrangianExtension.fromMark
#print axioms LagrangianExtension.fromMark_mark
#print axioms LagrangianExtension.equivalent_iff_marks
#print axioms PointedBraidedFusion.units
#print axioms PointedBraidedFusion.units_injective
#print axioms PointedBraidedFusion.units_full
#print axioms PointedBraidedFusion.q_map
#print axioms PointedBraidedFusion.full_of_injective
#print axioms PointedBraidedFusion.exists_embedding
#print axioms PointedBraidedFusion.exists_equivalence
#print axioms PointedBraidedFusion.over_iff
#print axioms PointedBraidedFusion.centralizes_units
#print axioms PointedBraidedFusion.metric_iff
#print axioms PointedBraidedFusion.Base
#print axioms PointedBraidedFusion.Base.dimension_iff
#print axioms PointedBraidedFusion.Base.Extension
#print axioms PointedBraidedFusion.Base.Extension.equivalent_iff
#print axioms PointedBraidedFusion.Base.Extension.presentation
#print axioms PointedBraidedFusion.Base.realize
#print axioms PointedBraidedFusion.Base.Presents.compare
#print axioms PointedBraidedFusion.Base.Components
#print axioms PointedBraidedFusion.Base.metricIso
#print axioms PointedBraidedFusion.Base.softIso
#print axioms PointedBraidedFusion.Base.exact_sequence
#print axioms PointedBraidedFusion.characterEquiv
#print axioms PointedBraidedFusion.self_character
#print axioms PointedBraidedFusion.repBase
#print axioms PointedBraidedFusion.rep_exact

-- The marked product from free induction on the Deligne product.
#print axioms PointedBraiding.raw_map
#print axioms PointedBraiding.recognize
#print axioms PointedBraiding.orthogonal_metric
#print axioms Witt.Product.pairValue
#print axioms PointedBraidedFusion.subgroup_embedding
#print axioms PointedBraidedFusion.centralizes_images
#print axioms PointedBraidedFusion.Base.pair_labels
#print axioms PointedBraidedFusion.Base.exists_anti
#print axioms PointedBraidedFusion.Base.marked_contraction
#print axioms PointedBraidedFusion.Base.fiber_embedding
#print axioms PointedBraidedFusion.Base.first_pair
#print axioms PointedBraidedFusion.Base.free_marks
#print axioms PointedBraidedFusion.Base.Represents
#print axioms PointedBraidedFusion.Base.represents_of_labels
#print axioms PointedBraidedFusion.Base.Induces
#print axioms PointedBraidedFusion.Base.condensation
#print axioms PointedBraidedFusion.function_dimension
#print axioms PointedBraidedFusion.rep_condensation
#print axioms PointedBraidedFusion.rep_product
