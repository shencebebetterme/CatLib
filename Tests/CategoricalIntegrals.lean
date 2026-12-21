/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 16:50:02 +08:00
-/
module

import CatLib.FusionCategory.Integrals.ModularLaws
import CatLib.FusionCategory.Integrals.ProjectiveCenter
import CatLib.HopfAlgebra.Indicators.Comparison
import CatLib.HopfAlgebra.Sweedler.CartanCounterexample
import CatLib.FusionCategory.Integrals.CartanRank
import CatLib.HopfAlgebra.Indicators.Gauge
import CatLib.HopfAlgebra.Indicators.CosemisimpleUnimodular

/-! # Integrals for finite tensor categories

Kenichi Shimizu, [arXiv:1702.02425v1](https://arxiv.org/abs/1702.02425v1).
-/

open CatLib FusionCenter Integrals

-- Section 3. The adjoint algebra, universal action and invertible characters.
#print axioms CentralEnd.finiteAdjunction
#print axioms CentralEnd.inductionHomEquiv
#print axioms inductionHomEquiv_app
#print axioms adjointAction
#print axioms adjointAction_mul
#print axioms character
#print axioms character_spec
#print axioms character_eq_counit

-- Sections 4.1–4.3. Modular object, cointegrals and integrals.
#print axioms central_iff
#print axioms IsCointegral
#print axioms cointegral_iff
#print axioms modular_object
#print axioms representable
#print axioms leftAction
#print axioms rightAction
#print axioms left_counit
#print axioms right_counit
#print axioms LeftInvariant
#print axioms RightInvariant
#print axioms HopfIndicator.coord_bijective
#print axioms HopfIndicator.coord_action
#print axioms HopfIndicator.invariant
#print axioms HopfIndicator.coinvariant

-- Theorems 4.8–4.9, Corollary 4.10 and Lemma 4.11.
#print axioms pairings
#print axioms left_integrals
#print axioms right_integrals
#print axioms dimensions
#print axioms exists_normalization
#print axioms left_iff
#print axioms right_iff
#print axioms right_character
#print axioms left_character
#print axioms left_eq_right_iff

-- Section 4.6. Maschke's theorem.
#print axioms semisimple_of_augmentation
#print axioms augmentation_of_semisimple
#print axioms maschke

-- Section 5. The integration functor and Theorems 5.5 and 5.7.
#print axioms transformEquiv
#print axioms transformEquiv_apply
#print axioms contraction
#print axioms integration
#print axioms projection_inclusion
#print axioms projection_epi
#print axioms trivial_of_action
#print axioms integration_trivial
#print axioms passage_epi
#print axioms ThroughProjective
#print axioms through_iff
#print axioms projective_iff

#print axioms stable_iff
#print axioms actionMap_apply
#print axioms centralElements
#print axioms centralElements_apply
#print axioms projective_center_iff

-- Section 6. Sweedler powers, indicators and Theorem 6.3.
#print axioms HopfIndicator.power
#print axioms HopfIndicator.traceIndicator
#print axioms HopfIndicator.traceIndicator_eq
#print axioms swap_left
#print axioms swap_right
#print axioms interchange
#print axioms contract_move
#print axioms shift_contract
#print axioms sweedlerPower_spec
#print axioms scale_sweedler
#print axioms value_spec
#print axioms value_independent
#print axioms indicator_eq
#print axioms HopfIndicator.close_step
#print axioms HopfIndicator.operator_power
#print axioms HopfIndicator.contract_apply
#print axioms HopfIndicator.sweedler_apply
#print axioms HopfIndicator.coord_power
#print axioms HopfIndicator.indicator_eq_trace

-- Theorem 5.8 as printed in v1 fails for Sweedler's four-dimensional Hopf algebra.
#print axioms cartanOver
#print axioms cartan_positive
#print axioms integrated_center_zero
#print axioms Sweedler.dimension
#print axioms Sweedler.lift
#print axioms Sweedler.delta_g
#print axioms Sweedler.delta_x
#print axioms Sweedler.center_scalar
#print axioms Sweedler.no_inner_inverse
#print axioms Sweedler.detects
#print axioms Sweedler.nonsemisimple
#print axioms Sweedler.cartan_gap
#print axioms Sweedler.cartan_counterexample

-- Theorem 5.8 under a symmetric trace hypothesis.
#print axioms ProjectiveTrace.sourceTrace
#print axioms ProjectiveTrace.targetTrace
#print axioms ProjectiveTrace.scalar
#print axioms ProjectiveTrace.SymmetricForm
#print axioms ProjectiveTrace.coevaluate
#print axioms ProjectiveTrace.component
#print axioms ProjectiveTrace.test_probe
#print axioms ProjectiveTrace.measure_coevaluate
#print axioms ProjectiveTrace.measure_probe
#print axioms ProjectiveTrace.presentation_epi
#print axioms ProjectiveTrace.split_factor
#print axioms ProjectiveTrace.measure_detects
#print axioms cartanCoordinates_injective
#print axioms cartanCoordinates_range
#print axioms cartan_rank_of_symmetric

-- Corollary 6.4 for tensor equivalences over any field.
#print axioms HopfIndicator.interleave
#print axioms HopfIndicator.step_mix
#print axioms HopfIndicator.mixed_power
#print axioms HopfIndicator.mixed_trace
#print axioms HopfIndicator.twist
#print axioms HopfIndicator.power_map
#print axioms HopfIndicator.traceIndicator_equiv
#print axioms HopfIndicator.gauge

-- Theorem 4.14 and Corollary 4.15.
#print axioms UnitLifting
#print axioms unitLifting_iff
#print axioms CU
#print axioms cu_iff
#print axioms cu_test
#print axioms HopfIndicator.cosemisimple_test
#print axioms HopfIndicator.unimodular_iff
#print axioms HopfIndicator.coord_unit
#print axioms HopfIndicator.cu_scalar
#print axioms HopfIndicator.cu_rep
#print axioms HopfIndicator.cu_lifting
#print axioms HopfIndicator.cu_gauge
