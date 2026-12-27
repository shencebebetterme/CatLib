/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 03:52:32 +08:00
-/
import CatLib.FusionCategory.Center.FactorizableRestriction
import CatLib.FusionCategory.Morita.OneSidedClasses
import CatLib.FusionCategory.Pointed.InductionStabilizer
import CatLib.GroupTheory.SymmetricPicard
import CatLib.Models.GradedVec.Twist.PointedCrossedModule
import papers.P20120201_Davydov_Nikshych_PicardCrossedModule.BoundaryUniqueness
import papers.P20120201_Davydov_Nikshych_PicardCrossedModule.Cokernel
import CatLib.TensorCategory.Center.TranslationRealization
import CatLib.TensorCategory.Center.InductionRealization
import CatLib.TensorCategory.Center.InductionInjectivity
import CatLib.TensorCategory.Center.PicardClasses
import CatLib.TensorCategory.Center.InnerDescent
import CatLib.TensorCategory.Center.BrauerPicard
import CatLib.FusionCategory.Morita.PicardConstraints
import CatLib.TensorCategory.Center.PicardCrossedModule
import CatLib.TensorCategory.Center.NormalizedInduction
import CatLib.TensorCategory.Center.MoritaInverse
import CatLib.TensorCategory.Center.InverseCriterion

/-! # Picard crossed modules -/

open CatLib PointedPicard

-- Definition 3.8 and general consequences of the two identities.
#print axioms CrossedModule
#print axioms CrossedModule.ker_central
#print axioms CrossedModule.range_normal

-- Trivializability and the induced equivalence on the positive section.
#print axioms BraidedAutEquivClass.trivialOn
#print axioms BraidedAutEquivClass.mem_trivialOn
#print axioms FusionCenter.map_positive
#print axioms FusionCenter.braidedInductionHom

-- Equations (57), (59) and the autoequivalence side of Corollaries 4.6 and 4.8.
#print axioms BraidedAutEquivClass.restricts_of_iff
#print axioms FusionCenter.negative_lift
#print axioms FusionCenter.exists_negative
#print axioms FusionCenter.restrictionHom
#print axioms FusionCenter.restriction_eq_iff
#print axioms FusionCenter.restriction_eq_one_iff
#print axioms FusionCenter.restriction_transparent
#print axioms FusionCenter.induced_positive
#print axioms FusionCenter.induced_negative
#print axioms FusionCenter.restrictionAction_val
#print axioms FusionCenter.restriction_equivariant
#print axioms DeligneTensorProduct.existsUnique_iso_of_exterior
#print axioms DeligneTensorProduct.existsUnique_monoidalIso_of_exterior
#print axioms DeligneTensorProduct.monoidallyIsomorphic_of_exterior
#print axioms DeligneTensorProduct.braided_comparison
#print axioms FusionCenter.centerProduct
#print axioms FusionCenter.extend_second
#print axioms FusionCenter.factorizableRestriction
#print axioms FusionCenter.factorizableCrossedModule

-- Proposition 5.1, Corollary 5.2 and Remark 5.3.
#print axioms AbelianThreeCocycle.modulePairing_apply
#print axioms AbelianThreeCocycle.modulePairing_diag
#print axioms AbelianThreeCocycle.modulePairing_polar
#print axioms AbelianThreeCocycle.braided_admissible
#print axioms AbelianThreeCocycle.modulePair_eq_iff
#print axioms AbelianThreeCocycle.modulePair_surjective
#print axioms AbelianThreeCocycle.moduleBijection
#print axioms AbelianThreeCocycle.moduleBijection_model

-- Proposition 5.5 and the module classes in Theorem 4.3.
#print axioms pointed_equivalence_iff
#print axioms TwistedGradedVec.SubgroupDatum.centralMap_iff
#print axioms TwistedGradedVec.SubgroupDatum.centralMap_nontrivial_iff
#print axioms TwistedGradedVec.SubgroupDatum.centralAction_iff
#print axioms TwistedGradedVec.SubgroupDatum.induction_equivalence_iff
#print axioms AbelianThreeCocycle.kernel_iff
#print axioms AbelianThreeCocycle.positive_equivalence_iff
#print axioms AbelianThreeCocycle.negative_kernel_iff
#print axioms AbelianThreeCocycle.negative_equivalence_iff
#print axioms AbelianThreeCocycle.bothInductions_iff
#print axioms AbelianThreeCocycle.invertibleClass_model
#print axioms AbelianThreeCocycle.picardParameters
#print axioms AbelianThreeCocycle.picardStabilizer
#print axioms AbelianThreeCocycle.parameter_model

-- Corollary 5.6 with the full test in Remark 5.7.
#print axioms PointedPicard.Pair.boundary_iff
#print axioms AbelianThreeCocycle.induction_on_lines_iff
#print axioms DavydovNikshych.Plane.perfect
#print axioms DavydovNikshych.Plane.nonunique
#print axioms DavydovNikshych.Plane.actual_boundary

-- Proposition 5.8, the two canonical inclusions, and the marked model.
#print axioms AbelianThreeCocycle.centralPairEquiv
#print axioms AbelianThreeCocycle.centralPair_form
#print axioms AbelianThreeCocycle.centralPair_pointed
#print axioms AbelianThreeCocycle.positive_pair
#print axioms AbelianThreeCocycle.negative_pair
#print axioms AbelianThreeCocycle.Marking.autEquiv
#print axioms AbelianThreeCocycle.Marking.autEquiv_iso
#print axioms AbelianThreeCocycle.doubleMarking
#print axioms AbelianThreeCocycle.orthogonalEquiv
#print axioms AbelianThreeCocycle.doubleOrthogonalEquiv

-- Equations (69)–(71), Proposition 5.11 and the multiplication in Proposition 5.12.
#print axioms PointedPicard.double
#print axioms PointedPicard.pairing
#print axioms PointedPicard.negative
#print axioms PointedPicard.double_negative
#print axioms PointedPicard.fixed
#print axioms PointedPicard.coordinates
#print axioms PointedPicard.admissible
#print axioms PointedPicard.Admissible.polarize
#print axioms PointedPicard.Admissible.bijective
#print axioms PointedPicard.parameters
#print axioms PointedPicard.shift_mul
#print axioms AbelianThreeCocycle.stabilizer_iff
#print axioms AbelianThreeCocycle.stabilizerEquiv

-- Remarks 5.13, 5.15 and Example 5.16(i).
#print axioms PointedPicard.shift_inv
#print axioms PointedPicard.Pair.formula
#print axioms PointedPicard.pairEquiv
#print axioms PointedPicard.boundary_bijective

-- Example 5.16(ii) and the corrected alternatives in (iii).
#print axioms ScalarCocycle.alternatingEquiv
#print axioms exists_sign_lift
#print axioms sign_lift_at
#print axioms CharacteristicPairing.kernelEquiv
#print axioms CharacteristicPairing.trivial_of_square
#print axioms CharacteristicPairing.split_iff
#print axioms parity_direct_factor
#print axioms CharacteristicPairing.extraEquiv
#print axioms PointedPicard.symmetricEquiv
#print axioms PointedPicard.symmetric_square
#print axioms PointedPicard.symmetric_nonsquare
#print axioms PointedPicard.symmetric_iff

-- §5.4. Equations (85)–(87) and the crossed module identities.
#print axioms PointedPicard.on_negative
#print axioms PointedPicard.boundary_apply
#print axioms PointedPicard.lift_double
#print axioms PointedPicard.shift_action
#print axioms PointedPicard.equivariant
#print axioms PointedPicard.peiffer
#print axioms PointedPicard.crossedModule

-- Corollary 4.8 on the actual pointed model. The action is (59) and the boundary is (57).
#print axioms CrossedModule.transport
#print axioms AbelianThreeCocycle.induction_coordinates
#print axioms AbelianThreeCocycle.autoCrossedModule
#print axioms AbelianThreeCocycle.action_conjugation
#print axioms AbelianThreeCocycle.boundary_coordinates
#print axioms AbelianThreeCocycle.boundary_restriction

-- Proposition 5.17.
#print axioms PointedPicard.fixes_radical
#print axioms PointedPicard.ker_iff
#print axioms PointedPicard.shift_radical
#print axioms PointedPicard.shift_induce
#print axioms PointedPicard.induce_injective
#print axioms PointedPicard.mem_induce_iff
#print axioms PointedPicard.radical_range
#print axioms PointedPicard.radicalEquiv

-- The pointed cokernel and a counterexample to Proposition 5.18.
#print axioms PointedPicard.onRadical
#print axioms PointedPicard.cokernelAction
#print axioms PointedPicard.lift_section
#print axioms PointedPicard.shear
#print axioms PointedPicard.split_image
#print axioms PointedPicard.cokernelAction_injective
#print axioms DavydovNikshych.nondegenerate
#print axioms DavydovNikshych.radical_eq
#print axioms DavydovNikshych.tannakian
#print axioms DavydovNikshych.nontrivial_hom
#print axioms DavydovNikshych.faithful
#print axioms DavydovNikshych.no_isomorphism
#print axioms DavydovNikshych.counterexample

-- Equation (23) on the entire module category.
#print axioms FusionCenter.InductionComparison.comparison_braided
#print axioms FusionCenter.InductionComparison.exists_boundary
#print axioms DualModuleCategory.induction_boundary
#print axioms AbelianThreeCocycle.monoidal_boundary_iff
#print axioms AbelianThreeCocycle.induction_restriction

-- From negative induction to the stabilizer, and the pointed realization.
#print axioms FusionCenter.exchange_positive
#print axioms FusionCenter.exchange_negative
#print axioms FusionCenter.braided_section
#print axioms FusionCenter.negative_section
#print axioms FusionCenter.induction_symmetry
#print axioms FusionCenter.induction_symmetry_boundary
#print axioms FusionCenter.induction_equivalence_iff
#print axioms DualModuleCategory.inductions_iff
#print axioms DualModuleCategory.inductionStabilizer
#print axioms DualModuleCategory.inductionStabilizer_eq_iff
#print axioms DualModuleCategory.inductionStabilizer_boundary
#print axioms AbelianThreeCocycle.exchange_character
#print axioms AbelianThreeCocycle.induction_character
#print axioms AbelianThreeCocycle.induction_shift
#print axioms AbelianThreeCocycle.inductionStabilizer_model
#print axioms AbelianThreeCocycle.inductionStabilizer_surjective

-- Theorem 4.3 on invertible bimodule classes and multiplication under a relative product.
#print axioms FusionCenter.exchange_square
#print axioms FiniteSemisimpleBimoduleCategory.IsOneSided
#print axioms FiniteSemisimpleBimoduleCategory.IsOneSided.negative_equivalence
#print axioms FiniteSemisimpleBimoduleCategory.IsOneSided.symmetry_transport
#print axioms FiniteSemisimpleBimoduleCategory.oneSided_iff_exchange
#print axioms FiniteSemisimpleBimoduleCategory.oneSided_iff_negative
#print axioms FiniteSemisimpleBimoduleCategory.IsOneSided.product_symmetry
#print axioms InvertibleBimoduleClass.oneSided_iff
#print axioms InvertibleBimoduleClass.OneSided.stabilizer_of
#print axioms InvertibleBimoduleClass.IsProduct.oneSided
#print axioms InvertibleBimoduleClass.IsProduct.stabilizer
#print axioms InvertibleBimoduleClass.IsProduct.boundary
#print axioms InvertibleBimoduleClass.stabilizer_regular

-- Theorem 4.1. Surjectivity in the exact module presentation.
#print axioms FusionCenter.induction_forget
#print axioms FusionCenter.finite_induced_of_forget
#print axioms FusionCenter.descend_between
#print axioms FusionCenter.freeInduction_finite
#print axioms FusionCenter.opposite_crossing
#print axioms FusionCenter.opposite_comparison
#print axioms FusionCenter.opposite_tensor
#print axioms FusionCenter.opposite_transport
#print axioms CentralEnd.induced_of_canonical_embedding
#print axioms CentralEnd.Realized
#print axioms CentralEnd.realize_quotient
#print axioms CentralEnd.realize
#print axioms CentralEnd.recover_action
#print axioms MoritaDualEquivalence.translation_of_comparison
#print axioms CentralEnd.realize_translation

-- Realization in Theorem 4.3 and Corollary 4.6.
#print axioms FusionCenter.inverse_reverses
#print axioms FusionCenter.undo_exchange
#print axioms FusionCenter.forget_induced_positive
#print axioms FusionCenter.recognize_induction
#print axioms FusionCenter.exchange_action
#print axioms FusionCenter.recognize_square
#print axioms DualModuleCategory.realize_stabilizer
#print axioms DualModuleCategory.realize_boundary

-- Recovering the exact module from its center symmetry.
#print axioms TensorFunctor.induced_of_universal
#print axioms TensorFunctor.induced_of_square
#print axioms DualModuleCategory.forget_exchanged_square
#print axioms DualModuleCategory.adjoint_of_stabilizer
#print axioms DualModuleCategory.moduleEquivalence_of_stabilizer
#print axioms DualModuleCategory.moduleEquivalence_of_boundary

-- Theorem 4.3 and Corollary 4.6 on equivalence classes.
#print axioms ModuleFunctor.centralTranslationCrossing
#print axioms ModuleFunctor.conjugateTranslation
#print axioms ModuleFunctor.conjugateTranslation_tensor
#print axioms ModuleFunctor.conjugate_action
#print axioms FusionCenter.finite_lift_unique
#print axioms DualModuleCategory.normalized_congr
#print axioms DualModuleCategory.forget_stabilizer
#print axioms DualModuleCategory.stabilizer_of_moduleEquivalence
#print axioms CatLib.PicardModule.equivalence
#print axioms CatLib.PicardModule.symmetry_eq_iff
#print axioms CatLib.PicardModule.symmetry_surjective
#print axioms CatLib.PicardClasses.stabilizerEquiv
#print axioms CatLib.PicardClasses.stabilizerEquiv_mk
#print axioms CatLib.PicardClasses.boundary
#print axioms CatLib.PicardClasses.boundaryEquiv
#print axioms CatLib.PicardClasses.boundaryEquiv_apply

-- The kernel of induction on tensor equivalences.
#print axioms TensorFunctor.induced_of_universal_fac
#print axioms TensorFunctor.induced_of_square_fac
#print axioms ActionEnd.NaturalAction.atUnit
#print axioms ActionEnd.NaturalAction.atUnit_one
#print axioms ActionEnd.NaturalAction.scalar_of_below
#print axioms ActionEnd.NaturalAction.invertible_of_scalar
#print axioms ActionEnd.NaturalAction.exists_scalar
#print axioms CentralEnd.canonicalOperations
#print axioms CentralEnd.canonicalOperations_unit
#print axioms CentralEnd.canonical_evaluation
#print axioms CentralEnd.canonical_detects
#print axioms CentralEnd.canonical_interpolates
#print axioms CentralEnd.canonical_character
#print axioms CentralEnd.scalar_of_trivial_lift
#print axioms EpiDescent.extend
#print axioms EpiDescent.hom_ext
#print axioms EpiDescent.extendIso
#print axioms CentralEnd.Inner.cross
#print axioms CentralEnd.Inner.central
#print axioms CentralEnd.Inner.cross_unit
#print axioms CentralEnd.Inner.cross_tensor
#print axioms CentralEnd.Inner.comp
#print axioms CentralEnd.Inner.whisker
#print axioms CentralEnd.Inner.factor
#print axioms CentralEnd.Inner.all_maps
#print axioms CentralEnd.Inner.pair_natural
#print axioms CentralEnd.Inner.exists_crossing
#print axioms CentralEnd.Inner.inner_of_trivial_lift

-- Theorem 4.1 in the exact Morita presentation, including relative products.
#print axioms CatLib.CentralEnd.Inner.Intertwiner
#print axioms CatLib.CentralEnd.Inner.intertwine
#print axioms CatLib.CentralEnd.Inner.cancel_left
#print axioms CatLib.CentralEnd.Inner.of_square
#print axioms CatLib.CentralEnd.algebra_of_common_action
#print axioms CatLib.CentralEnd.intertwiner_of_common_action
#print axioms CatLib.CentralEnd.equivalent_of_common_action
#print axioms CatLib.CentralEnd.equivalent_of_center
#print axioms CatLib.ModuleLineator.unitality_of_tensor
#print axioms CatLib.ModuleLineator.ofTensor
#print axioms CatLib.MoritaDualEquivalence.Comparison
#print axioms CatLib.MoritaDualEquivalence.Comparison.atObject
#print axioms CatLib.MoritaDualEquivalence.Comparison.bimodule
#print axioms CatLib.MoritaDualEquivalence.Comparison.equivalence
#print axioms CatLib.MoritaDualEquivalence.transportIso
#print axioms CatLib.MoritaDualEquivalence.transportIso_app
#print axioms CatLib.MoritaDualEquivalence.transportTensor
#print axioms CatLib.MoritaDualEquivalence.transportComparison
#print axioms CatLib.MoritaDualEquivalence.comparisonOfIntertwiner
#print axioms CatLib.MoritaDualEquivalence.endofunctor_equivalence
#print axioms CatLib.MoritaDualEquivalence.equivalent_of_intertwiner
#print axioms CatLib.MoritaDualEquivalence.comparison_of_translation
#print axioms CatLib.MoritaDualEquivalence.oppositeBraided
#print axioms CatLib.MoritaDualEquivalence.selected
#print axioms CatLib.MoritaDualEquivalence.selected_comparison
#print axioms CatLib.MoritaDualEquivalence.selected_translation
#print axioms CatLib.MoritaDualEquivalence.selected_iff
#print axioms CatLib.MoritaModule.equivalence
#print axioms CatLib.MoritaModule.transport
#print axioms CatLib.MoritaModule.transportClass
#print axioms CatLib.MoritaModule.transport_congr
#print axioms CatLib.MoritaModule.transport_injective
#print axioms CatLib.MoritaModule.transport_eq_iff
#print axioms CatLib.MoritaModule.transport_surjective
#print axioms CatLib.MoritaClasses.centerEquiv
#print axioms CatLib.MoritaClasses.centerEquiv_mk
#print axioms CatLib.MoritaClasses.transport_product
#print axioms CatLib.MoritaClasses.brauerPicardEquiv
#print axioms CatLib.MoritaClasses.group
#print axioms CatLib.MoritaClasses.brauerPicard
#print axioms CatLib.MoritaClasses.ofModule
#print axioms CatLib.MoritaClasses.brauerPicard_mk
#print axioms CatLib.MoritaClasses.mul_of_product

-- Positive right translations in Theorem 4.3 and Corollaries 4.6 and 4.8.
#print axioms CatLib.PositiveAction.reverseBoth
#print axioms CatLib.PositiveAction.sectionRight
#print axioms CatLib.PositiveAction.sectionRight_equivalence
#print axioms CatLib.PositiveAction.section_ext
#print axioms CatLib.PositiveAction.selected_square
#print axioms CatLib.PositiveAction.positive_iff
#print axioms CatLib.PositiveAction.dual
#print axioms CatLib.PositiveAction.dual_positive
#print axioms CatLib.PositiveAction.dual_fixes
#print axioms CatLib.PositiveAction.positive_invertible
#print axioms CatLib.PositiveAction.compare_right
#print axioms CatLib.PositiveAction.bimodule_of_left
#print axioms CatLib.PositiveAction.compare_sections
#print axioms CatLib.PositiveAction.inverse_comparison
#print axioms CatLib.PositiveAction.boundary_eq
#print axioms CatLib.PositiveAction.class_boundary_eq
#print axioms CatLib.PicardModule.positiveTest
#print axioms CatLib.PicardModule.morita
#print axioms CatLib.PicardModule.positive
#print axioms CatLib.PicardModule.positiveSymmetry
#print axioms CatLib.PicardModule.positiveSymmetry_eq_iff
#print axioms CatLib.PicardModule.positiveSymmetry_surjective
#print axioms CatLib.PicardClasses.positiveEquiv
#print axioms CatLib.PicardClasses.group
#print axioms CatLib.PicardClasses.positiveIso
#print axioms CatLib.PicardClasses.inclusion
#print axioms CatLib.PicardClasses.inclusion_mk
#print axioms CatLib.PicardClasses.inclusion_injective
#print axioms CatLib.PicardClasses.inclusion_range
#print axioms CatLib.PicardClasses.mul_of_product
#print axioms CatLib.PicardClasses.positiveBoundary
#print axioms CatLib.PicardClasses.positiveBoundaryIso
#print axioms CatLib.PicardClasses.positiveBoundaryIso_apply
#print axioms CatLib.PicardClasses.positiveBoundary_bijective_of_nondegenerate
#print axioms CatLib.PicardClasses.nondegenerateBoundaryIso
#print axioms CatLib.PicardClasses.nondegenerateBoundaryIso_apply
#print axioms CatLib.PicardClasses.nondegenerateBoundaryIso_mk
#print axioms CatLib.PicardClasses.nondegenerateBoundaryIso_mk_eq_iff
#print axioms CatLib.PicardClasses.nondegenerateBoundaryIso_action

-- In the fusion case the boundary lifts from classes to a monoidal equivalence.
#print axioms CatLib.PicardModule.picard_equivalent_braidedAutGroupoid
#print axioms CatLib.PicardModule.isCategoricalGroup
#print axioms CatLib.PicardModule.boundaryEquivalence_cls
#print axioms CatLib.PicardModule.boundaryEquivalence_aut
#print axioms CatLib.PicardModule.relativeProduct
#print axioms CatLib.PicardModule.tensorHom_iff_isProductMap
#print axioms CatLib.PicardModule.associator_iff_reassociation
#print axioms CatLib.PicardModule.leftUnitor_iff_isProductMap
#print axioms CatLib.PicardModule.rightUnitor_iff_isProductMap
#print axioms CatLib.PicardClasses.positiveAction
#print axioms CatLib.PicardClasses.positiveAction_apply
#print axioms CatLib.PicardClasses.positive_equivariant
#print axioms CatLib.PicardClasses.peiffer_of_commute
#print axioms CatLib.PicardClasses.factorizableModule

section Nondegenerate
open CategoryTheory
attribute [local instance] Abelian.hasFiniteBiproducts
universe u
variable (k : Type u) [Field k] [IsAlgClosed k] (C : Type (u+1)) [Category.{u} C]
    [BraidedFusionCategory k C] (nd : IsMugerNondegenerate C)

include nd in
example (g : BraidedAutEquivClass k C) :
    ∃! x : PicardClasses k C, PicardClasses.positiveBoundary k C x = g := by
  let e := PicardClasses.nondegenerateBoundaryIso k C nd
  exact ⟨e.symm g, e.apply_symm_apply g, fun _ h => e.injective (h.trans (e.apply_symm_apply g).symm)⟩

example (M : PicardModule k C) :
    PicardClasses.nondegenerateBoundaryIso k C nd (Quotient.mk _ M) =
      FusionCenter.restrictionHom k C M.positiveSymmetry :=
  PicardClasses.nondegenerateBoundaryIso_mk k C nd M

end Nondegenerate

-- Corollary 4.8 via central coefficients and commuting stabilizers.
#print axioms CatLib.SectionTransport.move
#print axioms CatLib.SectionTransport.move_coeff
#print axioms CatLib.SectionTransport.fixed_tensor
#print axioms CatLib.SectionTransport.fixed_unit
#print axioms CatLib.SectionTransport.move_plain
#print axioms CatLib.SectionTransport.move_comp
#print axioms CatLib.SectionTransport.move_left
#print axioms CatLib.SectionTransport.evaluate
#print axioms CatLib.SectionTransport.evaluate_coeff
#print axioms CatLib.SectionTransport.evaluate_plain
#print axioms CatLib.SectionTransport.evaluate_comp
#print axioms CatLib.SectionTransport.evaluate_left
#print axioms CatLib.SectionTransport.evaluate_post
#print axioms CatLib.SectionTransport.evaluate_pre
#print axioms CatLib.SectionTransport.evaluate_hom
#print axioms CatLib.SectionTransport.Moves.coeff
#print axioms CatLib.SectionTransport.Moves.unique
#print axioms CatLib.SectionTransport.Moves.plain
#print axioms CatLib.SectionTransport.Moves.comp
#print axioms CatLib.SectionTransport.Moves.map
#print axioms CatLib.SectionTransport.Moves.act
#print axioms CatLib.SectionTransport.Moves.identity
#print axioms CatLib.SectionTransport.Moves.shift
#print axioms CatLib.SectionTransport.Moves.left
#print axioms CatLib.SectionTransport.turn_tensor
#print axioms CatLib.SectionTransport.central_of_turn
#print axioms CatLib.SectionTransport.exists_coeff
#print axioms CatLib.SectionTransport.Compatible.moves
#print axioms CatLib.SectionTransport.Compatible.inverse
#print axioms CatLib.SectionTransport.Compatible.move_iso
#print axioms CatLib.SectionTransport.Pair.left
#print axioms CatLib.SectionTransport.Pair.comp
#print axioms CatLib.SectionTransport.Pair.braid
#print axioms CatLib.SectionTransport.Pair.braid_inv
#print axioms CatLib.SectionTransport.through_natural
#print axioms CatLib.SectionTransport.Moves.through
#print axioms CatLib.SectionTransport.shift_form
#print axioms CatLib.SectionTransport.transfer_linearity
#print axioms CatLib.SectionTransport.Moves.combine
#print axioms CatLib.SectionTransport.Comparison.transport
#print axioms CatLib.SectionTransport.combine_map
#print axioms CatLib.SectionTransport.patch_turn
#print axioms CatLib.SectionTransport.Comparison.compatible
#print axioms CatLib.SectionTransport.linear_iff
#print axioms CatLib.SectionTransport.tensor_step
#print axioms CatLib.SectionTransport.ev_left
#print axioms CatLib.SectionTransport.ev_positive
#print axioms CatLib.SectionTransport.inverse_μ
#print axioms CatLib.SectionTransport.ev_right
#print axioms CatLib.SectionTransport.component_linear
#print axioms CatLib.SectionTransport.component_tensor_iff
#print axioms CatLib.SectionTransport.ofIso
#print axioms CatLib.SectionTransport.comparison_iff
#print axioms CatLib.SectionTransport.lift_positive
#print axioms CatLib.SectionTransport.square
#print axioms CatLib.SectionTransport.agreement
#print axioms CatLib.SectionTransport.transported
#print axioms CatLib.SectionTransport.reflect
#print axioms CatLib.SectionTransport.commute
#print axioms CatLib.PicardClasses.stabilizers_commute
#print axioms CatLib.PicardClasses.positive_peiffer
#print axioms CatLib.PicardClasses.crossedModule
#print axioms CatLib.PicardClasses.crossedModule_boundary
#print axioms CatLib.PicardClasses.stabilizerModule
#print axioms CatLib.PicardClasses.stabilizerIso

-- Theorem 3.10, Lemmas 4.4 and 4.7 and Corollary 4.9 on representatives.
#print axioms CatLib.CentralRestriction.crossing
#print axioms CatLib.CentralRestriction.restricted
#print axioms CatLib.CentralRestriction.positive
#print axioms CatLib.CentralRestriction.positive_equivalence
#print axioms CatLib.SectionTransport.rightForget
#print axioms CatLib.SectionTransport.rightForget_μ
#print axioms CatLib.SectionTransport.natural
#print axioms CatLib.SectionTransport.right_factor
#print axioms CatLib.SectionTransport.positive_square
#print axioms CatLib.SectionTransport.cancel_right
#print axioms CatLib.SectionTransport.correction_μ
#print axioms CatLib.SectionTransport.correction_iff
#print axioms CatLib.SectionTransport.normalized
#print axioms CatLib.SectionTransport.normalized_μ
#print axioms CatLib.SectionTransport.normalized_iff
#print axioms CatLib.SectionTransport.boundary_comparison
#print axioms CatLib.SectionTransport.boundary_iff
#print axioms CatLib.SectionTransport.uncorrected_iff
#print axioms CatLib.SectionTransport.crossed_boundary_iff
#print axioms CatLib.SectionTransport.twist_boundary
#print axioms CatLib.SectionTransport.twist_peiffer
#print axioms CatLib.PicardModule.pull
#print axioms CatLib.PicardModule.pullDual
#print axioms CatLib.PicardModule.pullDual_equivalence
#print axioms CatLib.PicardModule.pull_square
#print axioms CatLib.PicardModule.intertwine
#print axioms CatLib.PicardModule.twist
#print axioms CatLib.PicardModule.twist_symmetry
#print axioms CatLib.PicardModule.twist_class

-- Theorems 4.1 and 4.3, products and inverses of exact representatives.
#print axioms CatLib.BalancedBifunctor.Evaluations.precompose
#print axioms CatLib.MoritaModule.mixed_realization
#print axioms CatLib.MoritaModule.evaluatedRex
#print axioms CatLib.MoritaModule.mixedEvaluations
#print axioms CatLib.MoritaModule.evalOuter
#print axioms CatLib.MoritaModule.eval_separator
#print axioms CatLib.MoritaModule.mixedProduct
#print axioms CatLib.MoritaModule.product_of_transport
#print axioms CatLib.MoritaModule.regular_class
#print axioms CatLib.MoritaModule.inverse_of_transport
#print axioms CatLib.PicardClasses.mul_eq_iff_product
#print axioms CatLib.PicardClasses.exists_product
#print axioms CatLib.PicardClasses.exists_inverse
#print axioms CatLib.MoritaModule.exists_product
#print axioms CatLib.MoritaClasses.mul_eq_iff_product
#print axioms CatLib.MoritaModule.exists_inverse
#print axioms CatLib.MoritaModule.inv_eq_iff

-- Remark 2.11 for finite linear bimodules, with the original actions.
#print axioms CatLib.FiniteAbelianCategory.projective_of_injective
#print axioms CatLib.exact_left_of_rex
#print axioms CatLib.InverseBimoduleCategories.preserves_monos
#print axioms CatLib.InverseBimoduleCategories.exact_left
#print axioms CatLib.InverseBimoduleCategories.translations_fully_faithful
#print axioms CatLib.InverseBimoduleCategories.translation_dimension
#print axioms CatLib.InverseBimoduleCategories.dual_equivalence
#print axioms CatLib.MoritaModule.rightLinear
#print axioms CatLib.BimoduleCategory.exact_of_translations
#print axioms CatLib.BimoduleCategory.toMorita
#print axioms CatLib.BimoduleCategory.recovered_right
#print axioms CatLib.BimoduleCategory.recovered_bimodule
#print axioms CatLib.BimoduleCategory.dualTranslations_iff
#print axioms CatLib.BimoduleCategory.exists_product
#print axioms CatLib.BimoduleCategory.mul_eq_iff_product
#print axioms CatLib.BimoduleCategory.inv_eq_iff
