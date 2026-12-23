/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 17:35:18 +08:00
-/
module

public import CatLib.TensorCategory.Module.ActionEnd.Reflection
public import CatLib.TensorCategory.Module.ActionEnd.Span
public import CatLib.TensorCategory.Module.ActionEnd.Multiplicity
public import CatLib.TensorCategory.Module.ActionEnd.Reconstruction
public import CatLib.TensorCategory.Module.ActionEnd.StableAlgebra
public import CatLib.TensorCategory.Module.ActionEnd.LeftExactness
public import CatLib.TensorCategory.Module.ActionEnd.SerreNaturality
public import CatLib.TensorCategory.Module.ActionEnd.SerreLineator
public import CatLib.TensorCategory.Module.ActionEnd.SymmetricForms
public import CatLib.TensorCategory.Module.ActionEnd.TensorParameter
public import CatLib.TensorCategory.Module.ActionEnd.RadicalCounterexample
public import CatLib.TensorCategory.Module.ActionEnd.SocleDuality
public import CatLib.TensorCategory.Module.ActionEnd.LoewyFiltration
public import CatLib.TensorCategory.Module.ActionEnd.RegularReynolds
public import CatLib.TensorCategory.Module.ActionEnd.SecondLayer
public import CatLib.RepresentationTheory.ExtensionTrace.SimpleModules
public import CatLib.TensorCategory.Module.ActionEnd.HochschildAction
public import CatLib.TensorCategory.Module.ActionEnd.ModularFrobenius
public import CatLib.TensorCategory.Module.ActionEnd.GaussSum
public import CatLib.TensorCategory.Module.ActionEnd.Cubic
public import CatLib.TensorCategory.Module.ActionEnd.ModularAction
public import CatLib.TensorCategory.Module.ActionEnd.DualCoproduct
public import CatLib.TensorCategory.Module.ActionEnd.SerreUniqueness
public import CatLib.TensorCategory.Module.ActionEnd.SerreLift
public import CatLib.TensorCategory.Module.ActionEnd.SerreComparison

/-! # Further results on the structure of (co)ends in finite tensor categories

Kenichi Shimizu, [arXiv:1801.02493v2](https://arxiv.org/abs/1801.02493v2).
-/

open CatLib

-- Section 3. The action adjunction and its end formula.
#check ActionEnd.projective_rex
#check ActionEnd.action
#check ActionEnd.projective_action
#check ActionEnd.raw_leftAdjoint
#check ActionEnd.right
#check ActionEnd.adj
#check ActionEnd.homEquiv
#check ActionEnd.integrand
#check ActionEnd.projection
#check ActionEnd.at_projection
#check ActionEnd.wedge
#check ActionEnd.isLimit
#check ActionEnd.hasEnd
#check ActionEnd.exact
#check ActionEnd.counit_cover
#check ActionEnd.counit_epi
#check ActionEnd.faithful
#check ActionEnd.action_monoidal
#check ActionEnd.projective_right

-- Sections 3.6–3.7. Central induction for the dual.
#check ActionEnd.crossings
#check ActionEnd.lift
#check ActionEnd.liftUnderlying
#check ActionEnd.actionComparison
#check ActionEnd.liftAdj
#check ActionEnd.morita
#check ActionEnd.inductionIso
#check ActionEnd.adjoint
#check ActionEnd.adjointIso

-- Section 4. Topologizing subcategories, quotient algebras and order reflection.
#check ActionEnd.reflection
#check ActionEnd.tau
#check ActionEnd.quotient
#check ActionEnd.fixed
#check ActionEnd.idempotent
#check ActionEnd.restrict
#check ActionEnd.restrict_fac
#check ActionEnd.restrictEquiv
#check ActionEnd.restrictedEquiv
#check ActionEnd.subcategoryLimit
#check ActionEnd.reduction_component
#check ActionEnd.subcategoryEnd
#check ActionEnd.reduction
#check ActionEnd.reduction_hom
#check ActionEnd.restrictEnd
#check ActionEnd.reduction_fac
#check ActionEnd.reduction_epi
#check ActionEnd.restrict_epi
#check ActionEnd.kernel_cover
#check ActionEnd.order_iff
#check ActionEnd.commutative_of_reverse
#check ActionEnd.algebra
#check ActionEnd.algebra_obj

-- Section 5.1. The class-function action.
#check ActionEnd.ClassFunctions
#check ActionEnd.star
#check ActionEnd.phi
#check ActionEnd.phi_apply
#check ActionEnd.phi_star
#check ActionEnd.star_one
#check ActionEnd.star_assoc
#check ActionEnd.moritaClassFunctions
#check ActionEnd.morita_star

-- Sections 5.2–5.3. Module traces and characters.
#check ActionEnd.serreDuality
#check ActionEnd.SerreNaturality
#check ActionEnd.SerreLineator
#check ActionEnd.IsPivotal
#check ActionEnd.InternalTrace
#check ActionEnd.serreTrace
#check ActionEnd.compatible_of_pivotal
#check ActionEnd.InternalTrace.character
#check ActionEnd.serre_character
#check ActionEnd.evaluation_tensor
#check ActionEnd.InternalTrace.character_transfer
#check ActionEnd.InternalTrace.character_tensor
#check ActionEnd.InternalTrace.tr_shortExact
#check ActionEnd.InternalTrace.character_shortExact
#check ActionEnd.InternalTrace.simpleValues
#check ActionEnd.InternalTrace.probe
#check ActionEnd.InternalTrace.independent
#check ActionEnd.InternalTrace.characterMap
#check ActionEnd.InternalTrace.characterMap_class
#check ActionEnd.InternalTrace.injective
#check ActionEnd.InternalTrace.intertwines

-- Section 5.4. Dual class functions and fusion consequences.
#check ActionEnd.dualAlgebra
#check ActionEnd.fusionCharacters
#check ActionEnd.dualGrothendieck
#check ActionEnd.multiplicity_criterion
#check ActionEnd.extension_comm_iff
#check ActionEnd.commutative_iff

-- Sections 6.1 and 6.5. The first layer of the filtration.
#check ActionEnd.layer
#check ActionEnd.layer_mono
#check ActionEnd.coordinates_iso
#check ActionEnd.firstEquiv
#check ActionEnd.first_span
#check ActionEnd.layer_top

-- Application of the action end to reconstruction of the module category.
#check ActionEnd.NaturalAction
#check ActionEnd.NaturalAction.eval_mul
#check ActionEnd.NaturalAction.restrict
#check ActionEnd.NaturalAction.toEnd
#check ActionEnd.NaturalAction.toEnd_eval
#check ActionEnd.NaturalAction.kill_extension
#check ActionEnd.NaturalAction.exists_below
#check ActionEnd.underlying
#check ActionEnd.operations
#check ActionEnd.operations_eval
#check ActionEnd.operations_detect
#check ActionEnd.operations_interpolate
#check ActionEnd.NaturalAction.toEnd_epi
#check ActionEnd.NaturalAction.eq_of_below
#check ActionEnd.NaturalAction.match_simple
#check ActionEnd.iso_of_equal_kernels
#check ActionEnd.NaturalAction.end_iso
#check ActionEnd.reconstruct

-- Theorem 4.9 for every module full subcategory.
#check ActionEnd.central_of_unit_epi
#check ActionEnd.induced_mul_counit
#check ActionEnd.commutative_induced
#check ActionEnd.delta_fac
#check ActionEnd.tauOplax
#check ActionEnd.moduleTau
#check ActionEnd.moduleQuotient
#check ActionEnd.moduleQuotient_iso
#check ActionEnd.quotientMon
#check ActionEnd.whisker_quotient_epi
#check ActionEnd.subcategoryAlgebra
#check ActionEnd.subcategoryAlgebra_obj
#check ActionEnd.lift_counit
#check ActionEnd.forget_mul
#check ActionEnd.reduction_central
#check ActionEnd.multiplication
#check ActionEnd.unit

-- Theorem 3.5 and the Frobenius property of Rex.
#check ProjectiveEvaluation.exists_partner
#check ProjectiveEvaluation.Partner.injective
#check ProjectiveEvaluation.Partner.lift_eq
#check ProjectiveEvaluation.injective_probe
#check ProjectiveEvaluation.rex_frobenius
#check ActionEnd.orbit_rightAdjoint
#check ActionEnd.coHomAdj
#check ActionEnd.action_preserves_limits
#check ActionEnd.action_rightAdjoint
#check ActionEnd.leftAdj
#check ActionEnd.cointegrand
#check ActionEnd.at_injection
#check ActionEnd.cowedge
#check ActionEnd.isColimit
#check ActionEnd.hasCoend
#check ActionEnd.endofunctor_frobenius
#check ActionEnd.injective_action
#check ActionEnd.left_exact
#check ActionEnd.unit_mono
#check ActionEnd.left_faithful
#check ActionEnd.coend_exact_faithful

-- The relative Serre functor and (5.2).
#check ActionEnd.Serre.relative
#check ActionEnd.Serre.pairing
#check ActionEnd.Serre.duality
#check ActionEnd.Serre.duality_eq
#check ActionEnd.Serre.natural
#check ActionEnd.Serre.duality_post
#check ActionEnd.Serre.duality_pre

-- The tensor comparison in (5.3) and Definition 5.6.
#check ActionEnd.Serre.secondIso
#check ActionEnd.Serre.twist
#check ActionEnd.Serre.twist_pair
#check ActionEnd.Serre.twisted
#check ActionEnd.Serre.pivotal_trace

-- Symmetric forms and Hochschild (co)homology, §§6.4 and 7.2.
#check NakayamaDuality
#check ProjectiveEvaluation.Partner.intoProbe
#check ProjectiveEvaluation.Partner.change_projection
#check ActionEnd.right_projectives
#check ActionEnd.secondAdj
#check ActionEnd.second_exact
#check ActionEnd.extAction
#check ActionEnd.extRight
#check ActionEnd.hochschildCohomology
#check ActionEnd.probeInternal
#check ActionEnd.onProbe
#check ActionEnd.onProbe_natural
#check ActionEnd.atPartner_natural
#check ActionEnd.nakayamaDuality
#check ActionEnd.classForms
#check ActionEnd.layerForms
#check ActionEnd.layerForms_natural
#check ActionEnd.subcategoryForms
#check ActionEnd.subcategoryForms_natural
#check ActionEnd.hochschildHomology

-- Naturality of (5.3) and Theorems 6.9 and 7.4.
#check ActionEnd.Serre.twist_tensor
#check ActionEnd.Serre.twist_module
#check ActionEnd.Serre.untwistAction
#check ActionEnd.secondComparison
#check ActionEnd.formsWith
#check ActionEnd.formsWith_left
#check ActionEnd.formsWith_right
#check ActionEnd.extWith
#check ActionEnd.extWith_left
#check ActionEnd.extWith_right

-- The failure of pointwise right exactness in §6.2.
#check Loewy.factors_iff
#check Loewy.semisimple_of_right_exact
#check Sweedler.radical_counterexample

-- Radical powers, socle layers and (6.6).
#check Loewy.stage_iff_socle
#check Loewy.stage_iff_length
#check Loewy.coradical
#check Loewy.factors_layer
#check Loewy.capitalSocle
#check Loewy.capitalSocle_eq
#check Loewy.kernel_cap

-- The filtration (6.3) and the filtered symmetric form comparison.
#check Loewy.uniform
#check Loewy.stabilization
#check Loewy.ideal
#check Loewy.ideal_projective
#check Loewy.filteredForms
#check Loewy.layer_injective
#check Loewy.increasing
#check Loewy.exhaustive

-- Theorem 6.4 and Corollary 6.5.
#check ActionEnd.reynolds
#check TensorFunctor.project_action
#check TensorFunctor.perfect_of_unimodular
#check Radford.Pairing.transport
#check ActionEnd.Reynolds.form
#check ActionEnd.Reynolds.form_apply
#check ActionEnd.Reynolds.annihilator
#check ActionEnd.Reynolds.kernel_test
#check ActionEnd.Reynolds.forQuotient
#check ActionEnd.Reynolds.ofRegular
#check ActionEnd.Reynolds.lift_mul
#check ActionEnd.Reynolds.lift_colimits
#check ActionEnd.Reynolds.exists_form
#check ActionEnd.Reynolds.ofUnimodular
#check ActionEnd.Reynolds.regular

-- Theorem 6.10, including the first filtration inclusion.
#check FiniteAbelianCategory.cover_ext
#check FiniteAbelianCategory.extend_covers
#check Loewy.proj_kernel
#check Loewy.cover_radical
#check Loewy.off_diagonal
#check Loewy.decompose
#check Loewy.radical_product
#check Loewy.commute
#check Loewy.diagonal_natural
#check Loewy.diagonal
#check Loewy.scalarLayer
#check Loewy.middle_comp
#check Loewy.pairLayer
#check Loewy.topPairing
#check Loewy.radicalExt
#check Loewy.selfExt
#check Loewy.splitDual
#check Loewy.splitForms
#check Loewy.splitDual_first
#check Loewy.splitForms_first
#check Loewy.secondLayer
#check Loewy.secondLayer_first

-- Theorem 6.11 in the self-extension quotient (6.19).
#check ExtensionTrace.leibniz
#check ExtensionTrace.unit
#check ExtensionTrace.inner
#check ExtensionTrace.classes
#check ExtensionTrace.trace
#check ExtensionTrace.trace_apply
#check ExtensionTrace.cyclic
#check ExtensionTrace.square_zero
#check ExtensionTrace.Block.inner_of_zero
#check ExtensionTrace.Block.derive
#check ExtensionTrace.Block.derive_entry
#check ExtensionTrace.Block.zero_of_trace
#check ExtensionTrace.Block.trace_derive
#check ExtensionTrace.Lifts.injective
#check ExtensionTrace.Lifts.surjective
#check ExtensionTrace.simultaneous
#check ExtensionTrace.radical_iff
#check ExtensionTrace.sections
#check ExtensionTrace.simple_injective
#check ExtensionTrace.decomposition
#check ExtensionTrace.decomposition_apply

-- Theorem 7.6 from Lyubashenko's relations (7.6).
#check AdjointEnd.Dinatural
#check AdjointEnd.Universal
#check AdjointEnd.regular
#check AdjointEnd.component
#check AdjointEnd.Universal.ext
#check AdjointEnd.Universal.pair
#check AdjointEnd.link_left
#check AdjointEnd.link_right
#check AdjointEnd.Universal.copairing_spec
#check AdjointEnd.Universal.unique_copairing
#check AdjointEnd.Q
#check AdjointEnd.Q_spec
#check AdjointEnd.Nondegenerate
#check AdjointEnd.normalized
#check AdjointEnd.fourier
#check AdjointEnd.twistOperator
#check AdjointEnd.twist_spec
#check AdjointEnd.ModularRelations
#check AdjointEnd.invertible
#check AdjointEnd.relations
#check AdjointEnd.comparison
#check AdjointEnd.hochschildAction
#check GradedModular.project_eq
#check GradedModular.total_apply
#check GradedModular.existsUnique
#check GradedModular.slide
#check GradedModular.onDegree_apply
#check GradedModular.fourth
#check GradedModular.third
#check GradedModular.from_relations

-- Modularity and the Frobenius pairing.
#check ActionEnd.Reynolds.exists_central_form
#check ActionEnd.Reynolds.dual_regular
#check AdjointEnd.right_ext
#check AdjointEnd.transparent_proj
#check AdjointEnd.transparent_simple
#check AdjointEnd.unimodular
#check AdjointEnd.exists_invariant
#check AdjointEnd.fourier_iso

-- Sliding and the twist element.
#check AdjointEnd.act_ext
#check AdjointEnd.act_tensor
#check AdjointEnd.twistElement_act
#check AdjointEnd.twist_act
#check AdjointEnd.test_spec
#check AdjointEnd.insert_proj
#check AdjointEnd.test_insert
#check AdjointEnd.insert_slide
#check AdjointEnd.mate_act
#check AdjointEnd.mate_twist
#check AdjointEnd.twisted_weight

-- Cubic modular relation.
#check AdjointEnd.twist_mul
#check AdjointEnd.twist_after_mul
#check AdjointEnd.mul_twist
#check AdjointEnd.slide_form
#check AdjointEnd.spun_fourier_twist
#check AdjointEnd.spun_proj
#check AdjointEnd.fourier_link
#check AdjointEnd.modular_braid
#check AdjointEnd.gauss_unit
#check AdjointEnd.modular_cube

-- The fourth power and Theorem 7.6 from modularity.
#check RibbonStructure.reverse
#check AdjointEnd.turn_act
#check AdjointEnd.turn_twist
#check AdjointEnd.turn_square
#check AdjointEnd.turn_Q
#check AdjointEnd.turn_adjoint_square
#check AdjointEnd.reverse_fourier
#check AdjointEnd.mixed
#check AdjointEnd.fourier_product
#check AdjointEnd.unit_fourier
#check AdjointEnd.fourier_aug
#check AdjointEnd.normalization_factor
#check AdjointEnd.fourth_factor
#check AdjointEnd.normalize
#check AdjointEnd.modular_relations
#check AdjointEnd.modular_action

-- Normalized integrals and Theorem 7.6 for either choice of sign.
#check AdjointEnd.coproduct_test
#check AdjointEnd.coproduct_act
#check AdjointEnd.coproduct_pair
#check AdjointEnd.insert_coproduct
#check AdjointEnd.contractions
#check AdjointEnd.left_integral
#check AdjointEnd.right_integral
#check AdjointEnd.coproduct_assoc
#check AdjointEnd.coalgebra
#check AdjointEnd.NormalizedIntegral
#check AdjointEnd.integral_iff
#check AdjointEnd.invariant_line
#check AdjointEnd.integral_exists
#check AdjointEnd.integral_sign
#check AdjointEnd.integral_relations
#check AdjointEnd.integral_action

-- Uniqueness in Definition 5.5.
#check ActionEnd.Serre.comparison
#check ActionEnd.Serre.comparison_pair
#check ActionEnd.Serre.comparison_unique

-- Module functor coherence in (5.3).
#check ActionEnd.Serre.source_eq
#check ActionEnd.Serre.source_pre
#check ActionEnd.Serre.source_act
#check ActionEnd.Serre.source_unit
#check ActionEnd.Serre.source_tensor
#check ActionEnd.Serre.source_target
#check ActionEnd.Serre.pairing_twist
#check ActionEnd.Serre.twist_unique
#check ActionEnd.Serre.liftPair_twist
#check ActionEnd.Serre.twist_unit
#check ActionEnd.Serre.twist_assoc

-- Definition 5.5 and the two bimodule squares in Appendix B.
#check ActionEnd.Serre.right_square
#check ActionEnd.Serre.left_square
#check ActionEnd.Serre.RightSquare
#check ActionEnd.Serre.LeftSquare
#check ActionEnd.Serre.duality_right
#check ActionEnd.Serre.duality_left
#check ActionEnd.Serre.unique_twist
#check ActionEnd.Serre.comparison_internal
#check ActionEnd.Serre.comparison_internal_unique
#check ActionEnd.Serre.LeftSquare.intertwines
#check ActionEnd.Serre.NaturalDuality
#check ActionEnd.Serre.NaturalDuality.pairing
#check ActionEnd.Serre.canonical_natural
#check ActionEnd.Serre.naturalIso
#check ActionEnd.Serre.unique_internal
