module

public import CatLib.TwoCategory.Structural

/-! # Structural theory of fusion 2-categories

The [proof guide](Structural.md) distinguishes results for general
Gray fusion 2-categories from the scalar pointed classification,
the regular-module Witt comparison and the remaining Morita problem.
-/

open CategoryTheory CatLib CatLib.TwoCategory

/-! ## 105. Décoppet · separability and dimension -/

#check Condensation.separable
#check Condensation.algebra_separable
#check Condensation.presentation
#check Condensation.equivalent_iff_morita
#check TwoCategory.condenses_iff_separable
#check TwoCategory.loopDim_eq_one_iff
#check TwoCategory.componentDim_componentOf
#check TwoCategory.dimension
#check TwoCategory.dimension_totallyPositive
#check TwoCategory.dimension_eq_zero_iff
#check TwoCategory.dimension_bound
#check TwoCategory.dimension_eq_card_iff_components_twoVect
#check TwoCategory.dimension_eq_sum_components
#check Linked.morita
#check Linked.loopDim_eq
#check Linked.equivalentCenters
#check Biequivalence.dimension_eq
#check Gray.IsFusion.dimension_ne_zero
#check Gray.IsFusion.dimension_of_invertibles
#check Gray.IsFusion.dimension_eq_one_iff_stronglyFusion
#check Gray.IsStronglyFusion.dimension_of_invertibles
#check Gray.IsStronglyFusion.all_invertible_iff
#check ModCat.dimension_eq
#check ModCat.dimension_center
#check ModCat.dimension_twisted
#check ModCat.dimension_graded_mul_twisted
#check GradedTwoVect.dimension_eq

/-! ## 106. Décoppet and Sanford · connected Morita representatives -/

#check Component.connected
#check Component.inclusion_iff
#check Component.reconstructionOfSeparable
#check Gray.MonoidStructure.unitComponent
#check Gray.MonoidStructure.DualPair.right_condenses
#check Gray.MonoidStructure.DualPair.left_condenses
#check Gray.IsFusion.unitComponent
#check Gray.IsFusion.connected_unitComponent
#check Gray.IsFusion.componentReconstruction
#check Gray.IsFusion.regularLoops
#check Gray.IsFusion.regularLoops_functor
#check Gray.IsFusion.reconstruction_iff
#check TwoCategory.generates_iff_linked
#check TwoCategory.DirectSum.simple_inclusion
#check Structural.connected_iff
#check Structural.connected_of_summands
#check Structural.comparison_iff
#check Structural.translation_iff_nondegenerate
#check Structural.translation_iff_loops
#check Structural.related_iff
#check Structural.related_iff_lagrangian
#check Structural.classifyAdd
#check Structural.present_tensor
#check Structural.present_reverse
#check Structural.zero_iff
#check Structural.unique_anisotropic
#check Structural.Twist.projection
#check Structural.Twist.kernel_comm
#check Structural.Twist.boundary
#check Structural.Twist.kernel_size
#check Structural.Resolution.exists_resolution
#check Structural.Resolution.nonsplit
#check Structural.Resolution.monoidal
#check Structural.Resolution.presentation
#check Structural.Resolution.transitive
#check Structural.Resolution.ratio_cocycle
#check Structural.Resolution.weight_eq
#check Structural.Resolution.kernelCosets
#check Structural.Resolution.translate
#check Structural.Resolution.full_support
#check Structural.Resolution.base
#check Structural.Resolution.simple_base
#check Structural.Resolution.neutral
#check Structural.Resolution.shift_label
#check Structural.Resolution.neutralEquivalence
#check Structural.Resolution.neutralLine
#check Structural.Resolution.translatedLine
#check Structural.Resolution.translation
#check Structural.Resolution.permutation_kernel
#check Structural.Resolution.trivial_action_iff
#check Structural.Resolution.localComparison
#check Structural.Resolution.reconstruction
#check Structural.Resolution.reduction
#check Structural.Resolution.compare
#check Structural.Resolution.dimension_block
#check Structural.Resolution.loop_dimension
#check Structural.Resolution.line_summand
#check Structural.Resolution.line_simple
#check Structural.Span.relative
#check Structural.Span.cocycle
#check Structural.Span.stabilizer
#check Structural.BinaryCover.nonsplit
#check Structural.BinaryCover.order
#check Structural.BinaryCover.diagonal_rank
#check Structural.BinaryCover.dimension_block
#check Structural.CentralAction.complete_iff
#check Structural.CentralAction.embedding
#check Structural.CentralAction.equivalence
#check Pointed.Rep.cosets_mk

/-! ## 107. Décoppet · graded extensions and obstructions -/

#check Structural.Rigidity.Sequence.component
#check Structural.Rigidity.Sequence.embed_local
#check Structural.Rigidity.Sequence.orthogonal
#check Structural.Rigidity.Sequence.factor
#check Structural.Rigidity.Sequence.rank
#check Structural.Rigidity.restriction_apply
#check Structural.Rigidity.obstruction_zero_iff
#check Structural.Rigidity.obstruction_retract
#check Structural.Rigidity.strictify
#check Structural.Rigidity.extension_iff
#check Structural.Rigidity.extensionClasses
#check Structural.Rigidity.extensionKernel
#check Structural.Rigidity.finite_extensions
#check Structural.Rigidity.conjugateGauge
#check Structural.Rigidity.obstructed_by_conjugacy
#check Structural.Rigidity.Wreath.sequence
#check Structural.Rigidity.Wreath.order_example
#check Structural.Rigidity.Wreath.klein_no_extension
#check Structural.Rigidity.Marked.finite_marked
#check Structural.Rigidity.Marked.card_marked_le
#check Structural.Rigidity.Marked.obstruction_specializes
#check Structural.Rigidity.Marked.specialize
#check Structural.Rigidity.Marked.formal
#check Structural.Symmetry.ofGauge
#check Structural.Symmetry.mul_gauge
#check Structural.Symmetry.degree
#check Structural.Symmetry.mem_range
#check Structural.Symmetry.kernel
#check Structural.Symmetry.order
#check Structural.Symmetry.finite

/-! ## 108. Décoppet et al. · classification, rank and rigidity -/

#check IsFourCocycle.pow_card
#check Structural.Rigidity.Presentation.rank_eq
#check Structural.Rigidity.Presentation.rank_invariant
#check Structural.Rigidity.exists_root_representative
#check Structural.Rigidity.exists_code
#check Structural.Rigidity.classify_surjective
#check Structural.Rigidity.finite_bounded_rank
#check Structural.Rigidity.lift_model
#check Structural.Rigidity.gauge_same_reduction
#check Structural.Rigidity.lift_gauge
#check Structural.Rigidity.lift_change
#check Structural.Rigidity.reductionEquiv
#check Structural.Rigidity.fourthEquiv
#check Structural.Rigidity.finite_maps
#check Structural.Rigidity.henselianFourth
#check Structural.Rigidity.formal_rigidity
#check Structural.Rigidity.formal_map_rigidity
#check Structural.Rigidity.seriesFourth
#check CatLib.finite_four_cohomology
#check Structural.Symmetry.reduction
#check Structural.Symmetry.formal
#check Structural.Symmetry.formal_degree
