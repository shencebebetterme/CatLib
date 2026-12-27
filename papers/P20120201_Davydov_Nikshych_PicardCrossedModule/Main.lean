/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 03:52:30 +08:00
-/
module

public import CatLib.FusionCategory.Center.FactorizableRestriction
public import CatLib.FusionCategory.Morita.OneSidedClasses
public import CatLib.FusionCategory.Pointed.InductionStabilizer
public import CatLib.GroupTheory.SymmetricPicard
public import CatLib.Models.GradedVec.Twist.PointedCrossedModule
public import papers.P20120201_Davydov_Nikshych_PicardCrossedModule.BoundaryUniqueness
public import papers.P20120201_Davydov_Nikshych_PicardCrossedModule.Cokernel
public import CatLib.TensorCategory.Center.TranslationRealization
public import CatLib.TensorCategory.Center.InductionRealization
public import CatLib.TensorCategory.Center.InductionInjectivity
public import CatLib.TensorCategory.Center.PicardClasses
public import CatLib.TensorCategory.Center.InnerDescent
public import CatLib.TensorCategory.Center.BrauerPicard
public import CatLib.FusionCategory.Morita.PicardConstraints
public import CatLib.TensorCategory.Center.PicardCrossedModule
public import CatLib.TensorCategory.Center.NormalizedInduction
public import CatLib.TensorCategory.Center.MoritaInverse
public import CatLib.TensorCategory.Center.InverseCriterion

/-! # The Picard crossed module of a braided tensor category

Alexei Davydov and Dmitri Nikshych, [arXiv:1202.0061](https://arxiv.org/abs/1202.0061).
-/

open CatLib PointedPicard

-- Definition 3.8 and general consequences of the two identities.
#check CrossedModule
#check CrossedModule.ker_central
#check CrossedModule.range_normal

-- Trivializability and the induced equivalence on the positive section.
#check BraidedAutEquivClass.trivialOn
#check BraidedAutEquivClass.mem_trivialOn
#check FusionCenter.map_positive
#check FusionCenter.braidedInductionHom

-- Equations (57), (59) and the autoequivalence side of Corollaries 4.6 and 4.8.
#check BraidedAutEquivClass.restricts_of_iff
#check FusionCenter.negative_lift
#check FusionCenter.exists_negative
#check FusionCenter.restrictionHom
#check FusionCenter.restriction_eq_iff
#check FusionCenter.restriction_eq_one_iff
#check FusionCenter.restriction_transparent
#check FusionCenter.induced_positive
#check FusionCenter.induced_negative
#check FusionCenter.restrictionAction_val
#check FusionCenter.restriction_equivariant
#check DeligneTensorProduct.monoidallyIsomorphic_of_exterior
#check DeligneTensorProduct.braided_comparison
#check FusionCenter.centerProduct
#check FusionCenter.extend_second
#check FusionCenter.factorizableRestriction
#check FusionCenter.factorizableCrossedModule

-- Proposition 5.1, Corollary 5.2 and Remark 5.3.
#check AbelianThreeCocycle.modulePairing_apply
#check AbelianThreeCocycle.modulePairing_diag
#check AbelianThreeCocycle.modulePairing_polar
#check AbelianThreeCocycle.braided_admissible
#check AbelianThreeCocycle.modulePair_eq_iff
#check AbelianThreeCocycle.modulePair_surjective
#check AbelianThreeCocycle.moduleBijection
#check AbelianThreeCocycle.moduleBijection_model

-- Proposition 5.5 and the module classes in Theorem 4.3.
#check pointed_equivalence_iff
#check TwistedGradedVec.SubgroupDatum.centralMap_iff
#check TwistedGradedVec.SubgroupDatum.centralMap_nontrivial_iff
#check TwistedGradedVec.SubgroupDatum.centralAction_iff
#check TwistedGradedVec.SubgroupDatum.induction_equivalence_iff
#check AbelianThreeCocycle.kernel_iff
#check AbelianThreeCocycle.positive_equivalence_iff
#check AbelianThreeCocycle.negative_kernel_iff
#check AbelianThreeCocycle.negative_equivalence_iff
#check AbelianThreeCocycle.bothInductions_iff
#check AbelianThreeCocycle.invertibleClass_model
#check AbelianThreeCocycle.picardParameters
#check AbelianThreeCocycle.picardStabilizer
#check AbelianThreeCocycle.parameter_model

-- Corollary 5.6 with the full test in Remark 5.7.
#check PointedPicard.Pair.boundary_iff
#check AbelianThreeCocycle.induction_on_lines_iff
#check DavydovNikshych.Plane.perfect
#check DavydovNikshych.Plane.nonunique
#check DavydovNikshych.Plane.actual_boundary

-- Proposition 5.8, the two canonical inclusions, and the marked model.
#check AbelianThreeCocycle.centralPairEquiv
#check AbelianThreeCocycle.centralPair_form
#check AbelianThreeCocycle.centralPair_pointed
#check AbelianThreeCocycle.positive_pair
#check AbelianThreeCocycle.negative_pair
#check AbelianThreeCocycle.Marking.autEquiv
#check AbelianThreeCocycle.Marking.autEquiv_iso
#check AbelianThreeCocycle.doubleMarking
#check AbelianThreeCocycle.orthogonalEquiv
#check AbelianThreeCocycle.doubleOrthogonalEquiv

-- Equations (69)–(71), Proposition 5.11 and the multiplication in Proposition 5.12.
#check PointedPicard.double
#check PointedPicard.pairing
#check PointedPicard.negative
#check PointedPicard.double_negative
#check PointedPicard.fixed
#check PointedPicard.coordinates
#check PointedPicard.admissible
#check PointedPicard.Admissible.polarize
#check PointedPicard.Admissible.bijective
#check PointedPicard.parameters
#check PointedPicard.shift_mul
#check AbelianThreeCocycle.stabilizer_iff
#check AbelianThreeCocycle.stabilizerEquiv

-- Remarks 5.13, 5.15 and Example 5.16(i).
#check PointedPicard.shift_inv
#check PointedPicard.Pair.formula
#check PointedPicard.pairEquiv
#check PointedPicard.boundary_bijective

-- Example 5.16(ii) and the corrected alternatives in (iii).
#check ScalarCocycle.alternatingEquiv
#check exists_sign_lift
#check sign_lift_at
#check CharacteristicPairing.kernelEquiv
#check CharacteristicPairing.trivial_of_square
#check CharacteristicPairing.split_iff
#check parity_direct_factor
#check CharacteristicPairing.extraEquiv
#check PointedPicard.symmetricEquiv
#check PointedPicard.symmetric_square
#check PointedPicard.symmetric_nonsquare
#check PointedPicard.symmetric_iff

-- §5.4. Equations (85)–(87) and the crossed module identities.
#check PointedPicard.on_negative
#check PointedPicard.boundary_apply
#check PointedPicard.lift_double
#check PointedPicard.shift_action
#check PointedPicard.equivariant
#check PointedPicard.peiffer
#check PointedPicard.crossedModule

-- Corollary 4.8 on the actual pointed model. The action is (59) and the boundary is (57).
#check CrossedModule.transport
#check AbelianThreeCocycle.induction_coordinates
#check AbelianThreeCocycle.autoCrossedModule
#check AbelianThreeCocycle.action_conjugation
#check AbelianThreeCocycle.boundary_coordinates
#check AbelianThreeCocycle.boundary_restriction

-- Proposition 5.17.
#check PointedPicard.fixes_radical
#check PointedPicard.ker_iff
#check PointedPicard.shift_radical
#check PointedPicard.shift_induce
#check PointedPicard.induce_injective
#check PointedPicard.mem_induce_iff
#check PointedPicard.radical_range
#check PointedPicard.radicalEquiv

-- The pointed cokernel and a counterexample to Proposition 5.18.
#check PointedPicard.onRadical
#check PointedPicard.cokernelAction
#check PointedPicard.lift_section
#check PointedPicard.shear
#check PointedPicard.split_image
#check PointedPicard.cokernelAction_injective
#check DavydovNikshych.nondegenerate
#check DavydovNikshych.radical_eq
#check DavydovNikshych.tannakian
#check DavydovNikshych.nontrivial_hom
#check DavydovNikshych.faithful
#check DavydovNikshych.no_isomorphism
#check DavydovNikshych.counterexample

-- Equation (23) on the entire module category.
#check FusionCenter.InductionComparison.comparison_braided
#check FusionCenter.InductionComparison.exists_boundary
#check DualModuleCategory.induction_boundary
#check AbelianThreeCocycle.monoidal_boundary_iff
#check AbelianThreeCocycle.induction_restriction

-- From negative induction to the stabilizer, and the pointed realization.
#check FusionCenter.exchange_positive
#check FusionCenter.exchange_negative
#check FusionCenter.braided_section
#check FusionCenter.negative_section
#check FusionCenter.induction_symmetry
#check FusionCenter.induction_symmetry_boundary
#check FusionCenter.induction_equivalence_iff
#check DualModuleCategory.inductions_iff
#check DualModuleCategory.inductionStabilizer
#check DualModuleCategory.inductionStabilizer_eq_iff
#check DualModuleCategory.inductionStabilizer_boundary
#check AbelianThreeCocycle.exchange_character
#check AbelianThreeCocycle.induction_character
#check AbelianThreeCocycle.induction_shift
#check AbelianThreeCocycle.inductionStabilizer_model
#check AbelianThreeCocycle.inductionStabilizer_surjective

-- Theorem 4.3 on invertible bimodule classes and multiplication under a relative product.
#check FusionCenter.exchange_square
#check FiniteSemisimpleBimoduleCategory.IsOneSided
#check FiniteSemisimpleBimoduleCategory.IsOneSided.negative_equivalence
#check FiniteSemisimpleBimoduleCategory.IsOneSided.symmetry_transport
#check FiniteSemisimpleBimoduleCategory.oneSided_iff_exchange
#check FiniteSemisimpleBimoduleCategory.oneSided_iff_negative
#check FiniteSemisimpleBimoduleCategory.IsOneSided.product_symmetry
#check InvertibleBimoduleClass.oneSided_iff
#check InvertibleBimoduleClass.OneSided.stabilizer_of
#check InvertibleBimoduleClass.IsProduct.oneSided
#check InvertibleBimoduleClass.IsProduct.stabilizer
#check InvertibleBimoduleClass.IsProduct.boundary
#check InvertibleBimoduleClass.stabilizer_regular

-- Theorem 4.1. Surjectivity in the exact module presentation.
#check FusionCenter.induction_forget
#check FusionCenter.finite_induced_of_forget
#check FusionCenter.descend_between
#check FusionCenter.freeInduction_finite
#check FusionCenter.opposite_crossing
#check FusionCenter.opposite_comparison
#check FusionCenter.opposite_tensor
#check FusionCenter.opposite_transport
#check CentralEnd.induced_of_canonical_embedding
#check CentralEnd.Realized
#check CentralEnd.realize_quotient
#check CentralEnd.realize
#check CentralEnd.recover_action
#check MoritaDualEquivalence.translation_of_comparison
#check CentralEnd.realize_translation

-- Realization in Theorem 4.3 and Corollary 4.6.
#check FusionCenter.inverse_reverses
#check FusionCenter.undo_exchange
#check FusionCenter.forget_induced_positive
#check FusionCenter.recognize_induction
#check FusionCenter.exchange_action
#check FusionCenter.recognize_square
#check DualModuleCategory.realize_stabilizer
#check DualModuleCategory.realize_boundary

-- Recovering the exact module from its center symmetry.
#check TensorFunctor.induced_of_universal
#check TensorFunctor.induced_of_square
#check DualModuleCategory.forget_exchanged_square
#check DualModuleCategory.adjoint_of_stabilizer
#check DualModuleCategory.moduleEquivalence_of_stabilizer
#check DualModuleCategory.moduleEquivalence_of_boundary

-- Theorem 4.3 and Corollary 4.6 on equivalence classes.
#check ModuleFunctor.centralTranslationCrossing
#check ModuleFunctor.conjugateTranslation
#check ModuleFunctor.conjugateTranslation_tensor
#check ModuleFunctor.conjugate_action
#check FusionCenter.finite_lift_unique
#check DualModuleCategory.normalized_congr
#check DualModuleCategory.forget_stabilizer
#check DualModuleCategory.stabilizer_of_moduleEquivalence
#check CatLib.PicardModule.equivalence
#check CatLib.PicardModule.symmetry_eq_iff
#check CatLib.PicardModule.symmetry_surjective
#check CatLib.PicardClasses.stabilizerEquiv
#check CatLib.PicardClasses.stabilizerEquiv_mk
#check CatLib.PicardClasses.boundary
#check CatLib.PicardClasses.boundaryEquiv
#check CatLib.PicardClasses.boundaryEquiv_apply

-- The kernel of induction on tensor equivalences.
#check TensorFunctor.induced_of_universal_fac
#check TensorFunctor.induced_of_square_fac
#check ActionEnd.NaturalAction.atUnit
#check ActionEnd.NaturalAction.atUnit_one
#check ActionEnd.NaturalAction.scalar_of_below
#check ActionEnd.NaturalAction.invertible_of_scalar
#check ActionEnd.NaturalAction.exists_scalar
#check CentralEnd.canonicalOperations
#check CentralEnd.canonicalOperations_unit
#check CentralEnd.canonical_evaluation
#check CentralEnd.canonical_detects
#check CentralEnd.canonical_interpolates
#check CentralEnd.canonical_character
#check CentralEnd.scalar_of_trivial_lift
#check EpiDescent.extend
#check EpiDescent.hom_ext
#check EpiDescent.extendIso
#check CentralEnd.Inner.cross
#check CentralEnd.Inner.central
#check CentralEnd.Inner.cross_unit
#check CentralEnd.Inner.cross_tensor
#check CentralEnd.Inner.comp
#check CentralEnd.Inner.whisker
#check CentralEnd.Inner.factor
#check CentralEnd.Inner.all_maps
#check CentralEnd.Inner.pair_natural
#check CentralEnd.Inner.exists_crossing
#check CentralEnd.Inner.inner_of_trivial_lift

-- Theorem 4.1 in the exact Morita presentation, including relative products.
#check CatLib.CentralEnd.Inner.Intertwiner
#check CatLib.CentralEnd.Inner.intertwine
#check CatLib.CentralEnd.Inner.cancel_left
#check CatLib.CentralEnd.Inner.of_square
#check CatLib.CentralEnd.algebra_of_common_action
#check CatLib.CentralEnd.intertwiner_of_common_action
#check CatLib.CentralEnd.equivalent_of_common_action
#check CatLib.CentralEnd.equivalent_of_center
#check CatLib.ModuleLineator.unitality_of_tensor
#check CatLib.ModuleLineator.ofTensor
#check CatLib.MoritaDualEquivalence.Comparison
#check CatLib.MoritaDualEquivalence.Comparison.atObject
#check CatLib.MoritaDualEquivalence.Comparison.bimodule
#check CatLib.MoritaDualEquivalence.Comparison.equivalence
#check CatLib.MoritaDualEquivalence.transportIso
#check CatLib.MoritaDualEquivalence.transportIso_app
#check CatLib.MoritaDualEquivalence.transportTensor
#check CatLib.MoritaDualEquivalence.transportComparison
#check CatLib.MoritaDualEquivalence.comparisonOfIntertwiner
#check CatLib.MoritaDualEquivalence.endofunctor_equivalence
#check CatLib.MoritaDualEquivalence.equivalent_of_intertwiner
#check CatLib.MoritaDualEquivalence.comparison_of_translation
#check CatLib.MoritaDualEquivalence.oppositeBraided
#check CatLib.MoritaDualEquivalence.selected
#check CatLib.MoritaDualEquivalence.selected_comparison
#check CatLib.MoritaDualEquivalence.selected_translation
#check CatLib.MoritaDualEquivalence.selected_iff
#check CatLib.MoritaModule.equivalence
#check CatLib.MoritaModule.transport
#check CatLib.MoritaModule.transportClass
#check CatLib.MoritaModule.transport_congr
#check CatLib.MoritaModule.transport_injective
#check CatLib.MoritaModule.transport_eq_iff
#check CatLib.MoritaModule.transport_surjective
#check CatLib.MoritaClasses.centerEquiv
#check CatLib.MoritaClasses.centerEquiv_mk
#check CatLib.MoritaClasses.transport_product
#check CatLib.MoritaClasses.brauerPicardEquiv
#check CatLib.MoritaClasses.group
#check CatLib.MoritaClasses.brauerPicard
#check CatLib.MoritaClasses.ofModule
#check CatLib.MoritaClasses.brauerPicard_mk
#check CatLib.MoritaClasses.mul_of_product

-- Positive right translations in Theorem 4.3 and Corollaries 4.6 and 4.8.
#check CatLib.PositiveAction.reverseBoth
#check CatLib.PositiveAction.sectionRight
#check CatLib.PositiveAction.sectionRight_equivalence
#check CatLib.PositiveAction.section_ext
#check CatLib.PositiveAction.selected_square
#check CatLib.PositiveAction.positive_iff
#check CatLib.PositiveAction.dual
#check CatLib.PositiveAction.dual_positive
#check CatLib.PositiveAction.dual_fixes
#check CatLib.PositiveAction.positive_invertible
#check CatLib.PositiveAction.compare_right
#check CatLib.PositiveAction.bimodule_of_left
#check CatLib.PositiveAction.compare_sections
#check CatLib.PositiveAction.inverse_comparison
#check CatLib.PositiveAction.boundary_eq
#check CatLib.PositiveAction.class_boundary_eq
#check CatLib.PicardModule.positiveTest
#check CatLib.PicardModule.morita
#check CatLib.PicardModule.positive
#check CatLib.PicardModule.positiveSymmetry
#check CatLib.PicardModule.positiveSymmetry_eq_iff
#check CatLib.PicardModule.positiveSymmetry_surjective
#check CatLib.PicardClasses.positiveEquiv
#check CatLib.PicardClasses.group
#check CatLib.PicardClasses.positiveIso
#check CatLib.PicardClasses.inclusion
#check CatLib.PicardClasses.inclusion_mk
#check CatLib.PicardClasses.inclusion_injective
#check CatLib.PicardClasses.inclusion_range
#check CatLib.PicardClasses.mul_of_product
#check CatLib.PicardClasses.positiveBoundary
#check CatLib.PicardClasses.positiveBoundaryIso
#check CatLib.PicardClasses.positiveBoundaryIso_apply
#check CatLib.PicardClasses.positiveBoundary_bijective_of_nondegenerate
#check CatLib.PicardClasses.nondegenerateBoundaryIso
#check CatLib.PicardClasses.nondegenerateBoundaryIso_apply
#check CatLib.PicardClasses.nondegenerateBoundaryIso_mk
#check CatLib.PicardClasses.nondegenerateBoundaryIso_mk_eq_iff
#check CatLib.PicardClasses.nondegenerateBoundaryIso_action

-- In the fusion case the boundary lifts from classes to a monoidal equivalence.
#check CatLib.PicardModule.picard_equivalent_braidedAutGroupoid
#check CatLib.PicardModule.isCategoricalGroup
#check CatLib.PicardModule.boundaryEquivalence_cls
#check CatLib.PicardModule.boundaryEquivalence_aut
#check CatLib.PicardModule.relativeProduct
#check CatLib.PicardModule.tensorHom_iff_isProductMap
#check CatLib.PicardModule.associator_iff_reassociation
#check CatLib.PicardModule.leftUnitor_iff_isProductMap
#check CatLib.PicardModule.rightUnitor_iff_isProductMap
#check CatLib.PicardClasses.positiveAction
#check CatLib.PicardClasses.positiveAction_apply
#check CatLib.PicardClasses.positive_equivariant
#check CatLib.PicardClasses.peiffer_of_commute
#check CatLib.PicardClasses.factorizableModule

-- Corollary 4.8 via central coefficients and commuting stabilizers.
#check CatLib.SectionTransport.move
#check CatLib.SectionTransport.move_coeff
#check CatLib.SectionTransport.fixed_tensor
#check CatLib.SectionTransport.fixed_unit
#check CatLib.SectionTransport.move_plain
#check CatLib.SectionTransport.move_comp
#check CatLib.SectionTransport.move_left
#check CatLib.SectionTransport.evaluate
#check CatLib.SectionTransport.evaluate_coeff
#check CatLib.SectionTransport.evaluate_plain
#check CatLib.SectionTransport.evaluate_comp
#check CatLib.SectionTransport.evaluate_left
#check CatLib.SectionTransport.evaluate_post
#check CatLib.SectionTransport.evaluate_pre
#check CatLib.SectionTransport.evaluate_hom
#check CatLib.SectionTransport.Moves.coeff
#check CatLib.SectionTransport.Moves.unique
#check CatLib.SectionTransport.Moves.plain
#check CatLib.SectionTransport.Moves.comp
#check CatLib.SectionTransport.Moves.map
#check CatLib.SectionTransport.Moves.act
#check CatLib.SectionTransport.Moves.identity
#check CatLib.SectionTransport.Moves.shift
#check CatLib.SectionTransport.Moves.left
#check CatLib.SectionTransport.turn_tensor
#check CatLib.SectionTransport.central_of_turn
#check CatLib.SectionTransport.exists_coeff
#check CatLib.SectionTransport.Compatible.moves
#check CatLib.SectionTransport.Compatible.inverse
#check CatLib.SectionTransport.Compatible.move_iso
#check CatLib.SectionTransport.Pair.left
#check CatLib.SectionTransport.Pair.comp
#check CatLib.SectionTransport.Pair.braid
#check CatLib.SectionTransport.Pair.braid_inv
#check CatLib.SectionTransport.through_natural
#check CatLib.SectionTransport.Moves.through
#check CatLib.SectionTransport.shift_form
#check CatLib.SectionTransport.transfer_linearity
#check CatLib.SectionTransport.Moves.combine
#check CatLib.SectionTransport.Comparison.transport
#check CatLib.SectionTransport.combine_map
#check CatLib.SectionTransport.patch_turn
#check CatLib.SectionTransport.Comparison.compatible
#check CatLib.SectionTransport.linear_iff
#check CatLib.SectionTransport.tensor_step
#check CatLib.SectionTransport.ev_left
#check CatLib.SectionTransport.ev_positive
#check CatLib.SectionTransport.inverse_μ
#check CatLib.SectionTransport.ev_right
#check CatLib.SectionTransport.component_linear
#check CatLib.SectionTransport.component_tensor_iff
#check CatLib.SectionTransport.ofIso
#check CatLib.SectionTransport.comparison_iff
#check CatLib.SectionTransport.lift_positive
#check CatLib.SectionTransport.square
#check CatLib.SectionTransport.agreement
#check CatLib.SectionTransport.transported
#check CatLib.SectionTransport.reflect
#check CatLib.SectionTransport.commute
#check CatLib.PicardClasses.stabilizers_commute
#check CatLib.PicardClasses.positive_peiffer
#check CatLib.PicardClasses.crossedModule
#check CatLib.PicardClasses.crossedModule_boundary
#check CatLib.PicardClasses.stabilizerModule
#check CatLib.PicardClasses.stabilizerIso

-- Theorem 3.10, Lemmas 4.4 and 4.7 and Corollary 4.9 on representatives.
#check CatLib.CentralRestriction.crossing
#check CatLib.CentralRestriction.restricted
#check CatLib.CentralRestriction.positive
#check CatLib.CentralRestriction.positive_equivalence
#check CatLib.SectionTransport.rightForget
#check CatLib.SectionTransport.rightForget_μ
#check CatLib.SectionTransport.natural
#check CatLib.SectionTransport.right_factor
#check CatLib.SectionTransport.positive_square
#check CatLib.SectionTransport.cancel_right
#check CatLib.SectionTransport.correction_μ
#check CatLib.SectionTransport.correction_iff
#check CatLib.SectionTransport.normalized
#check CatLib.SectionTransport.normalized_μ
#check CatLib.SectionTransport.normalized_iff
#check CatLib.SectionTransport.boundary_comparison
#check CatLib.SectionTransport.boundary_iff
#check CatLib.SectionTransport.uncorrected_iff
#check CatLib.SectionTransport.crossed_boundary_iff
#check CatLib.SectionTransport.twist_boundary
#check CatLib.SectionTransport.twist_peiffer
#check CatLib.PicardModule.pull
#check CatLib.PicardModule.pullDual
#check CatLib.PicardModule.pullDual_equivalence
#check CatLib.PicardModule.pull_square
#check CatLib.PicardModule.intertwine
#check CatLib.PicardModule.twist
#check CatLib.PicardModule.twist_symmetry
#check CatLib.PicardModule.twist_class

-- Theorems 4.1 and 4.3, products and inverses of exact representatives.
#check CatLib.BalancedBifunctor.Evaluations.precompose
#check CatLib.MoritaModule.mixed_realization
#check CatLib.MoritaModule.evaluatedRex
#check CatLib.MoritaModule.mixedEvaluations
#check CatLib.MoritaModule.evalOuter
#check CatLib.MoritaModule.eval_separator
#check CatLib.MoritaModule.mixedProduct
#check CatLib.MoritaModule.product_of_transport
#check CatLib.MoritaModule.regular_class
#check CatLib.MoritaModule.inverse_of_transport
#check CatLib.PicardClasses.mul_eq_iff_product
#check CatLib.PicardClasses.exists_product
#check CatLib.PicardClasses.exists_inverse
#check CatLib.MoritaModule.exists_product
#check CatLib.MoritaClasses.mul_eq_iff_product
#check CatLib.MoritaModule.exists_inverse
#check CatLib.MoritaModule.inv_eq_iff

-- Remark 2.11 for finite linear bimodules, with the original actions.
#check CatLib.FiniteAbelianCategory.projective_of_injective
#check CatLib.exact_left_of_rex
#check CatLib.InverseBimoduleCategories.preserves_monos
#check CatLib.InverseBimoduleCategories.exact_left
#check CatLib.InverseBimoduleCategories.translations_fully_faithful
#check CatLib.InverseBimoduleCategories.translation_dimension
#check CatLib.InverseBimoduleCategories.dual_equivalence
#check CatLib.MoritaModule.rightLinear
#check CatLib.BimoduleCategory.exact_of_translations
#check CatLib.BimoduleCategory.toMorita
#check CatLib.BimoduleCategory.recovered_right
#check CatLib.BimoduleCategory.recovered_bimodule
#check CatLib.BimoduleCategory.dualTranslations_iff
#check CatLib.BimoduleCategory.exists_product
#check CatLib.BimoduleCategory.mul_eq_iff_product
#check CatLib.BimoduleCategory.inv_eq_iff
