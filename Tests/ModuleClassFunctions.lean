/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 17:35:19 +08:00
-/
module

import CatLib.TensorCategory.Module.ActionEnd.Reflection
import CatLib.TensorCategory.Module.ActionEnd.Span
import CatLib.TensorCategory.Module.ActionEnd.Multiplicity
import CatLib.TensorCategory.Module.ActionEnd.Reconstruction
import CatLib.TensorCategory.Module.ActionEnd.StableAlgebra
import CatLib.TensorCategory.Module.ActionEnd.LeftExactness
import CatLib.TensorCategory.Module.ActionEnd.SerreNaturality
import CatLib.TensorCategory.Module.ActionEnd.SerreLineator
import CatLib.TensorCategory.Module.ActionEnd.SymmetricForms
import CatLib.TensorCategory.Module.ActionEnd.TensorParameter
import CatLib.TensorCategory.Module.ActionEnd.RadicalCounterexample
import CatLib.TensorCategory.Module.ActionEnd.SocleDuality
import CatLib.TensorCategory.Module.ActionEnd.LoewyFiltration
import CatLib.TensorCategory.Module.ActionEnd.RegularReynolds
import CatLib.TensorCategory.Module.ActionEnd.SecondLayer
import CatLib.RepresentationTheory.ExtensionTrace.SimpleModules
import CatLib.TensorCategory.Module.ActionEnd.HochschildAction
import CatLib.TensorCategory.Module.ActionEnd.ModularFrobenius
import CatLib.TensorCategory.Module.ActionEnd.GaussSum
import CatLib.TensorCategory.Module.ActionEnd.Cubic
import CatLib.TensorCategory.Module.ActionEnd.ModularAction
import CatLib.TensorCategory.Module.ActionEnd.DualCoproduct
import CatLib.TensorCategory.Module.ActionEnd.SerreUniqueness
import CatLib.TensorCategory.Module.ActionEnd.SerreLift
import CatLib.TensorCategory.Module.ActionEnd.SerreComparison

/-! # Further results on the structure of (co)ends in finite tensor categories

Kenichi Shimizu, [arXiv:1801.02493v2](https://arxiv.org/abs/1801.02493v2).
-/

open CatLib

-- Section 3. The action adjunction and its end formula.
#print axioms ActionEnd.projective_rex
#print axioms ActionEnd.action
#print axioms ActionEnd.projective_action
#print axioms ActionEnd.raw_leftAdjoint
#print axioms ActionEnd.right
#print axioms ActionEnd.adj
#print axioms ActionEnd.homEquiv
#print axioms ActionEnd.integrand
#print axioms ActionEnd.projection
#print axioms ActionEnd.at_projection
#print axioms ActionEnd.wedge
#print axioms ActionEnd.isLimit
#print axioms ActionEnd.hasEnd
#print axioms ActionEnd.exact
#print axioms ActionEnd.counit_cover
#print axioms ActionEnd.counit_epi
#print axioms ActionEnd.faithful
#print axioms ActionEnd.action_monoidal
#print axioms ActionEnd.projective_right

-- Sections 3.6–3.7. Central induction for the dual.
#print axioms ActionEnd.crossings
#print axioms ActionEnd.lift
#print axioms ActionEnd.liftUnderlying
#print axioms ActionEnd.actionComparison
#print axioms ActionEnd.liftAdj
#print axioms ActionEnd.morita
#print axioms ActionEnd.inductionIso
#print axioms ActionEnd.adjoint
#print axioms ActionEnd.adjointIso

-- Section 4. Topologizing subcategories, quotient algebras and order reflection.
#print axioms ActionEnd.reflection
#print axioms ActionEnd.tau
#print axioms ActionEnd.quotient
#print axioms ActionEnd.fixed
#print axioms ActionEnd.idempotent
#print axioms ActionEnd.restrict
#print axioms ActionEnd.restrict_fac
#print axioms ActionEnd.restrictEquiv
#print axioms ActionEnd.restrictedEquiv
#print axioms ActionEnd.subcategoryLimit
#print axioms ActionEnd.reduction_component
#print axioms ActionEnd.subcategoryEnd
#print axioms ActionEnd.reduction
#print axioms ActionEnd.reduction_hom
#print axioms ActionEnd.restrictEnd
#print axioms ActionEnd.reduction_fac
#print axioms ActionEnd.reduction_epi
#print axioms ActionEnd.restrict_epi
#print axioms ActionEnd.kernel_cover
#print axioms ActionEnd.order_iff
#print axioms ActionEnd.commutative_of_reverse
#print axioms ActionEnd.algebra
#print axioms ActionEnd.algebra_obj

-- Section 5.1. The class-function action.
#print axioms ActionEnd.ClassFunctions
#print axioms ActionEnd.star
#print axioms ActionEnd.phi
#print axioms ActionEnd.phi_apply
#print axioms ActionEnd.phi_star
#print axioms ActionEnd.star_one
#print axioms ActionEnd.star_assoc
#print axioms ActionEnd.moritaClassFunctions
#print axioms ActionEnd.morita_star

-- Sections 5.2–5.3. Module traces and characters.
#print axioms ActionEnd.serreDuality
#print axioms ActionEnd.SerreNaturality
#print axioms ActionEnd.SerreLineator
#print axioms ActionEnd.IsPivotal
#print axioms ActionEnd.InternalTrace
#print axioms ActionEnd.serreTrace
#print axioms ActionEnd.compatible_of_pivotal
#print axioms ActionEnd.InternalTrace.character
#print axioms ActionEnd.serre_character
#print axioms ActionEnd.evaluation_tensor
#print axioms ActionEnd.InternalTrace.character_transfer
#print axioms ActionEnd.InternalTrace.character_tensor
#print axioms ActionEnd.InternalTrace.tr_shortExact
#print axioms ActionEnd.InternalTrace.character_shortExact
#print axioms ActionEnd.InternalTrace.simpleValues
#print axioms ActionEnd.InternalTrace.probe
#print axioms ActionEnd.InternalTrace.independent
#print axioms ActionEnd.InternalTrace.characterMap
#print axioms ActionEnd.InternalTrace.characterMap_class
#print axioms ActionEnd.InternalTrace.injective
#print axioms ActionEnd.InternalTrace.intertwines

-- Section 5.4. Dual class functions and fusion consequences.
#print axioms ActionEnd.dualAlgebra
#print axioms ActionEnd.fusionCharacters
#print axioms ActionEnd.dualGrothendieck
#print axioms ActionEnd.multiplicity_criterion
#print axioms ActionEnd.extension_comm_iff
#print axioms ActionEnd.commutative_iff

-- Sections 6.1 and 6.5. The first layer of the filtration.
#print axioms ActionEnd.layer
#print axioms ActionEnd.layer_mono
#print axioms ActionEnd.coordinates_iso
#print axioms ActionEnd.firstEquiv
#print axioms ActionEnd.first_span
#print axioms ActionEnd.layer_top

-- Application of the action end to reconstruction of the module category.
#print axioms ActionEnd.NaturalAction
#print axioms ActionEnd.NaturalAction.eval_mul
#print axioms ActionEnd.NaturalAction.restrict
#print axioms ActionEnd.NaturalAction.toEnd
#print axioms ActionEnd.NaturalAction.toEnd_eval
#print axioms ActionEnd.NaturalAction.kill_extension
#print axioms ActionEnd.NaturalAction.exists_below
#print axioms ActionEnd.underlying
#print axioms ActionEnd.operations
#print axioms ActionEnd.operations_eval
#print axioms ActionEnd.operations_detect
#print axioms ActionEnd.operations_interpolate
#print axioms ActionEnd.NaturalAction.toEnd_epi
#print axioms ActionEnd.NaturalAction.eq_of_below
#print axioms ActionEnd.NaturalAction.match_simple
#print axioms ActionEnd.iso_of_equal_kernels
#print axioms ActionEnd.NaturalAction.end_iso
#print axioms ActionEnd.reconstruct

-- Theorem 4.9 for every module full subcategory.
#print axioms ActionEnd.central_of_unit_epi
#print axioms ActionEnd.induced_mul_counit
#print axioms ActionEnd.commutative_induced
#print axioms ActionEnd.delta_fac
#print axioms ActionEnd.tauOplax
#print axioms ActionEnd.moduleTau
#print axioms ActionEnd.moduleQuotient
#print axioms ActionEnd.moduleQuotient_iso
#print axioms ActionEnd.quotientMon
#print axioms ActionEnd.whisker_quotient_epi
#print axioms ActionEnd.subcategoryAlgebra
#print axioms ActionEnd.subcategoryAlgebra_obj
#print axioms ActionEnd.lift_counit
#print axioms ActionEnd.forget_mul
#print axioms ActionEnd.reduction_central
#print axioms ActionEnd.multiplication
#print axioms ActionEnd.unit

-- Theorem 3.5 and the Frobenius property of Rex.
#print axioms ProjectiveEvaluation.exists_partner
#print axioms ProjectiveEvaluation.Partner.injective
#print axioms ProjectiveEvaluation.Partner.lift_eq
#print axioms ProjectiveEvaluation.injective_probe
#print axioms ProjectiveEvaluation.rex_frobenius
#print axioms ActionEnd.orbit_rightAdjoint
#print axioms ActionEnd.coHomAdj
#print axioms ActionEnd.action_preserves_limits
#print axioms ActionEnd.action_rightAdjoint
#print axioms ActionEnd.leftAdj
#print axioms ActionEnd.cointegrand
#print axioms ActionEnd.at_injection
#print axioms ActionEnd.cowedge
#print axioms ActionEnd.isColimit
#print axioms ActionEnd.hasCoend
#print axioms ActionEnd.endofunctor_frobenius
#print axioms ActionEnd.injective_action
#print axioms ActionEnd.left_exact
#print axioms ActionEnd.unit_mono
#print axioms ActionEnd.left_faithful
#print axioms ActionEnd.coend_exact_faithful

-- The relative Serre functor and (5.2).
#print axioms ActionEnd.Serre.relative
#print axioms ActionEnd.Serre.pairing
#print axioms ActionEnd.Serre.duality
#print axioms ActionEnd.Serre.duality_eq
#print axioms ActionEnd.Serre.natural
#print axioms ActionEnd.Serre.duality_post
#print axioms ActionEnd.Serre.duality_pre

-- The tensor comparison in (5.3) and Definition 5.6.
#print axioms ActionEnd.Serre.secondIso
#print axioms ActionEnd.Serre.twist
#print axioms ActionEnd.Serre.twist_pair
#print axioms ActionEnd.Serre.twisted
#print axioms ActionEnd.Serre.pivotal_trace

-- Symmetric forms and Hochschild (co)homology, §§6.4 and 7.2.
#print axioms NakayamaDuality
#print axioms ProjectiveEvaluation.Partner.intoProbe
#print axioms ProjectiveEvaluation.Partner.change_projection
#print axioms ActionEnd.right_projectives
#print axioms ActionEnd.secondAdj
#print axioms ActionEnd.second_exact
#print axioms ActionEnd.extAction
#print axioms ActionEnd.extRight
#print axioms ActionEnd.hochschildCohomology
#print axioms ActionEnd.probeInternal
#print axioms ActionEnd.onProbe
#print axioms ActionEnd.onProbe_natural
#print axioms ActionEnd.atPartner_natural
#print axioms ActionEnd.nakayamaDuality
#print axioms ActionEnd.classForms
#print axioms ActionEnd.layerForms
#print axioms ActionEnd.layerForms_natural
#print axioms ActionEnd.subcategoryForms
#print axioms ActionEnd.subcategoryForms_natural
#print axioms ActionEnd.hochschildHomology

-- Naturality of (5.3) and Theorems 6.9 and 7.4.
#print axioms ActionEnd.Serre.twist_tensor
#print axioms ActionEnd.Serre.twist_module
#print axioms ActionEnd.Serre.untwistAction
#print axioms ActionEnd.secondComparison
#print axioms ActionEnd.formsWith
#print axioms ActionEnd.formsWith_left
#print axioms ActionEnd.formsWith_right
#print axioms ActionEnd.extWith
#print axioms ActionEnd.extWith_left
#print axioms ActionEnd.extWith_right

-- The failure of pointwise right exactness in §6.2.
#print axioms Loewy.factors_iff
#print axioms Loewy.semisimple_of_right_exact
#print axioms Sweedler.radical_counterexample

-- Radical powers, socle layers and (6.6).
#print axioms Loewy.stage_iff_socle
#print axioms Loewy.stage_iff_length
#print axioms Loewy.coradical
#print axioms Loewy.factors_layer
#print axioms Loewy.capitalSocle
#print axioms Loewy.capitalSocle_eq
#print axioms Loewy.kernel_cap

-- The filtration (6.3) and the filtered symmetric form comparison.
#print axioms Loewy.uniform
#print axioms Loewy.stabilization
#print axioms Loewy.ideal
#print axioms Loewy.ideal_projective
#print axioms Loewy.filteredForms
#print axioms Loewy.layer_injective
#print axioms Loewy.increasing
#print axioms Loewy.exhaustive

-- Theorem 6.4 and Corollary 6.5.
#print axioms ActionEnd.reynolds
#print axioms TensorFunctor.project_action
#print axioms TensorFunctor.perfect_of_unimodular
#print axioms Radford.Pairing.transport
#print axioms ActionEnd.Reynolds.form
#print axioms ActionEnd.Reynolds.form_apply
#print axioms ActionEnd.Reynolds.annihilator
#print axioms ActionEnd.Reynolds.kernel_test
#print axioms ActionEnd.Reynolds.forQuotient
#print axioms ActionEnd.Reynolds.ofRegular
#print axioms ActionEnd.Reynolds.lift_mul
#print axioms ActionEnd.Reynolds.lift_colimits
#print axioms ActionEnd.Reynolds.exists_form
#print axioms ActionEnd.Reynolds.ofUnimodular
#print axioms ActionEnd.Reynolds.regular

-- Theorem 6.10, including the first filtration inclusion.
#print axioms FiniteAbelianCategory.cover_ext
#print axioms FiniteAbelianCategory.extend_covers
#print axioms Loewy.proj_kernel
#print axioms Loewy.cover_radical
#print axioms Loewy.off_diagonal
#print axioms Loewy.decompose
#print axioms Loewy.radical_product
#print axioms Loewy.commute
#print axioms Loewy.diagonal_natural
#print axioms Loewy.diagonal
#print axioms Loewy.scalarLayer
#print axioms Loewy.middle_comp
#print axioms Loewy.pairLayer
#print axioms Loewy.topPairing
#print axioms Loewy.radicalExt
#print axioms Loewy.selfExt
#print axioms Loewy.splitDual
#print axioms Loewy.splitForms
#print axioms Loewy.splitDual_first
#print axioms Loewy.splitForms_first
#print axioms Loewy.secondLayer
#print axioms Loewy.secondLayer_first

-- Theorem 6.11 in the self-extension quotient (6.19).
#print axioms ExtensionTrace.leibniz
#print axioms ExtensionTrace.unit
#print axioms ExtensionTrace.inner
#print axioms ExtensionTrace.classes
#print axioms ExtensionTrace.trace
#print axioms ExtensionTrace.trace_apply
#print axioms ExtensionTrace.cyclic
#print axioms ExtensionTrace.square_zero
#print axioms ExtensionTrace.Block.inner_of_zero
#print axioms ExtensionTrace.Block.derive
#print axioms ExtensionTrace.Block.derive_entry
#print axioms ExtensionTrace.Block.zero_of_trace
#print axioms ExtensionTrace.Block.trace_derive
#print axioms ExtensionTrace.Lifts.injective
#print axioms ExtensionTrace.Lifts.surjective
#print axioms ExtensionTrace.simultaneous
#print axioms ExtensionTrace.radical_iff
#print axioms ExtensionTrace.sections
#print axioms ExtensionTrace.simple_injective
#print axioms ExtensionTrace.decomposition
#print axioms ExtensionTrace.decomposition_apply

-- Theorem 7.6 from Lyubashenko's relations (7.6).
#print axioms AdjointEnd.Dinatural
#print axioms AdjointEnd.Universal
#print axioms AdjointEnd.regular
#print axioms AdjointEnd.component
#print axioms AdjointEnd.Universal.ext
#print axioms AdjointEnd.Universal.pair
#print axioms AdjointEnd.link_left
#print axioms AdjointEnd.link_right
#print axioms AdjointEnd.Universal.copairing_spec
#print axioms AdjointEnd.Universal.unique_copairing
#print axioms AdjointEnd.Q
#print axioms AdjointEnd.Q_spec
#print axioms AdjointEnd.Nondegenerate
#print axioms AdjointEnd.normalized
#print axioms AdjointEnd.fourier
#print axioms AdjointEnd.twistOperator
#print axioms AdjointEnd.twist_spec
#print axioms AdjointEnd.ModularRelations
#print axioms AdjointEnd.invertible
#print axioms AdjointEnd.relations
#print axioms AdjointEnd.comparison
#print axioms AdjointEnd.hochschildAction
#print axioms GradedModular.project_eq
#print axioms GradedModular.total_apply
#print axioms GradedModular.existsUnique
#print axioms GradedModular.slide
#print axioms GradedModular.onDegree_apply
#print axioms GradedModular.fourth
#print axioms GradedModular.third
#print axioms GradedModular.from_relations

-- Modularity and the Frobenius pairing.
#print axioms ActionEnd.Reynolds.exists_central_form
#print axioms ActionEnd.Reynolds.dual_regular
#print axioms AdjointEnd.right_ext
#print axioms AdjointEnd.transparent_proj
#print axioms AdjointEnd.transparent_simple
#print axioms AdjointEnd.unimodular
#print axioms AdjointEnd.exists_invariant
#print axioms AdjointEnd.fourier_iso

-- Sliding and the twist element.
#print axioms AdjointEnd.act_ext
#print axioms AdjointEnd.act_tensor
#print axioms AdjointEnd.twistElement_act
#print axioms AdjointEnd.twist_act
#print axioms AdjointEnd.test_spec
#print axioms AdjointEnd.insert_proj
#print axioms AdjointEnd.test_insert
#print axioms AdjointEnd.insert_slide
#print axioms AdjointEnd.mate_act
#print axioms AdjointEnd.mate_twist
#print axioms AdjointEnd.twisted_weight

-- Cubic modular relation.
#print axioms AdjointEnd.twist_mul
#print axioms AdjointEnd.twist_after_mul
#print axioms AdjointEnd.mul_twist
#print axioms AdjointEnd.slide_form
#print axioms AdjointEnd.spun_fourier_twist
#print axioms AdjointEnd.spun_proj
#print axioms AdjointEnd.fourier_link
#print axioms AdjointEnd.modular_braid
#print axioms AdjointEnd.gauss_unit
#print axioms AdjointEnd.modular_cube

-- The fourth power and Theorem 7.6 from modularity.
#print axioms RibbonStructure.reverse
#print axioms AdjointEnd.turn_act
#print axioms AdjointEnd.turn_twist
#print axioms AdjointEnd.turn_square
#print axioms AdjointEnd.turn_Q
#print axioms AdjointEnd.turn_adjoint_square
#print axioms AdjointEnd.reverse_fourier
#print axioms AdjointEnd.mixed
#print axioms AdjointEnd.fourier_product
#print axioms AdjointEnd.unit_fourier
#print axioms AdjointEnd.fourier_aug
#print axioms AdjointEnd.normalization_factor
#print axioms AdjointEnd.fourth_factor
#print axioms AdjointEnd.normalize
#print axioms AdjointEnd.modular_relations
#print axioms AdjointEnd.modular_action

-- Normalized integrals and Theorem 7.6 for either choice of sign.
#print axioms AdjointEnd.coproduct_test
#print axioms AdjointEnd.coproduct_act
#print axioms AdjointEnd.coproduct_pair
#print axioms AdjointEnd.insert_coproduct
#print axioms AdjointEnd.contractions
#print axioms AdjointEnd.left_integral
#print axioms AdjointEnd.right_integral
#print axioms AdjointEnd.coproduct_assoc
#print axioms AdjointEnd.coalgebra
#print axioms AdjointEnd.NormalizedIntegral
#print axioms AdjointEnd.integral_iff
#print axioms AdjointEnd.invariant_line
#print axioms AdjointEnd.integral_exists
#print axioms AdjointEnd.integral_sign
#print axioms AdjointEnd.integral_relations
#print axioms AdjointEnd.integral_action

-- Uniqueness in Definition 5.5.
#print axioms ActionEnd.Serre.comparison
#print axioms ActionEnd.Serre.comparison_pair
#print axioms ActionEnd.Serre.comparison_unique

-- Module functor coherence in (5.3).
#print axioms ActionEnd.Serre.source_eq
#print axioms ActionEnd.Serre.source_pre
#print axioms ActionEnd.Serre.source_act
#print axioms ActionEnd.Serre.source_unit
#print axioms ActionEnd.Serre.source_tensor
#print axioms ActionEnd.Serre.source_target
#print axioms ActionEnd.Serre.pairing_twist
#print axioms ActionEnd.Serre.twist_unique
#print axioms ActionEnd.Serre.liftPair_twist
#print axioms ActionEnd.Serre.twist_unit
#print axioms ActionEnd.Serre.twist_assoc

-- Definition 5.5 and the two bimodule squares in Appendix B.
#print axioms ActionEnd.Serre.right_square
#print axioms ActionEnd.Serre.left_square
#print axioms ActionEnd.Serre.RightSquare
#print axioms ActionEnd.Serre.LeftSquare
#print axioms ActionEnd.Serre.duality_right
#print axioms ActionEnd.Serre.duality_left
#print axioms ActionEnd.Serre.unique_twist
#print axioms ActionEnd.Serre.comparison_internal
#print axioms ActionEnd.Serre.comparison_internal_unique
#print axioms ActionEnd.Serre.LeftSquare.intertwines
#print axioms ActionEnd.Serre.NaturalDuality
#print axioms ActionEnd.Serre.NaturalDuality.pairing
#print axioms ActionEnd.Serre.canonical_natural
#print axioms ActionEnd.Serre.naturalIso
#print axioms ActionEnd.Serre.unique_internal
