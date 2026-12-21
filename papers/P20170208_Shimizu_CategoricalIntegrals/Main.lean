/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 16:50:01 +08:00
-/
module

public import CatLib.FusionCategory.Integrals.ModularLaws
public import CatLib.FusionCategory.Integrals.ProjectiveCenter
public import CatLib.HopfAlgebra.Indicators.Comparison
public import CatLib.HopfAlgebra.Sweedler.CartanCounterexample
public import CatLib.FusionCategory.Integrals.CartanRank
public import CatLib.HopfAlgebra.Indicators.Gauge
public import CatLib.HopfAlgebra.Indicators.CosemisimpleUnimodular

/-! # Integrals for finite tensor categories

Kenichi Shimizu, [arXiv:1702.02425v1](https://arxiv.org/abs/1702.02425v1).
-/

open CatLib FusionCenter Integrals

-- Section 3. The adjoint algebra, universal action and invertible characters.
#check CentralEnd.finiteAdjunction
#check CentralEnd.inductionHomEquiv
#check inductionHomEquiv_app
#check adjointAction
#check adjointAction_mul
#check character
#check character_spec
#check character_eq_counit

-- Sections 4.1–4.3. Modular object, cointegrals and integrals.
#check central_iff
#check IsCointegral
#check cointegral_iff
#check modular_object
#check representable
#check leftAction
#check rightAction
#check left_counit
#check right_counit
#check LeftInvariant
#check RightInvariant
#check HopfIndicator.coord_bijective
#check HopfIndicator.coord_action
#check HopfIndicator.invariant
#check HopfIndicator.coinvariant

-- Theorems 4.8–4.9, Corollary 4.10 and Lemma 4.11.
#check pairings
#check left_integrals
#check right_integrals
#check dimensions
#check exists_normalization
#check left_iff
#check right_iff
#check right_character
#check left_character
#check left_eq_right_iff

-- Section 4.6. Maschke's theorem.
#check semisimple_of_augmentation
#check augmentation_of_semisimple
#check maschke

-- Section 5. The integration functor and Theorems 5.5 and 5.7.
#check transformEquiv
#check transformEquiv_apply
#check contraction
#check integration
#check projection_inclusion
#check projection_epi
#check trivial_of_action
#check integration_trivial
#check passage_epi
#check ThroughProjective
#check through_iff
#check projective_iff

#check stable_iff
#check actionMap_apply
#check centralElements
#check centralElements_apply
#check projective_center_iff

-- Section 6. Sweedler powers, indicators and Theorem 6.3.
#check HopfIndicator.power
#check HopfIndicator.traceIndicator
#check HopfIndicator.traceIndicator_eq
#check swap_left
#check swap_right
#check interchange
#check contract_move
#check shift_contract
#check sweedlerPower_spec
#check scale_sweedler
#check value_spec
#check value_independent
#check indicator_eq
#check HopfIndicator.close_step
#check HopfIndicator.operator_power
#check HopfIndicator.contract_apply
#check HopfIndicator.sweedler_apply
#check HopfIndicator.coord_power
#check HopfIndicator.indicator_eq_trace

-- Theorem 5.8 as printed in v1 fails for Sweedler's four-dimensional Hopf algebra.
#check cartanOver
#check cartan_positive
#check integrated_center_zero
#check Sweedler.dimension
#check Sweedler.lift
#check Sweedler.delta_g
#check Sweedler.delta_x
#check Sweedler.center_scalar
#check Sweedler.no_inner_inverse
#check Sweedler.detects
#check Sweedler.nonsemisimple
#check Sweedler.cartan_gap
#check Sweedler.cartan_counterexample

-- Theorem 5.8 under a symmetric trace hypothesis.
#check ProjectiveTrace.sourceTrace
#check ProjectiveTrace.targetTrace
#check ProjectiveTrace.scalar
#check ProjectiveTrace.SymmetricForm
#check ProjectiveTrace.coevaluate
#check ProjectiveTrace.component
#check ProjectiveTrace.test_probe
#check ProjectiveTrace.measure_coevaluate
#check ProjectiveTrace.measure_probe
#check ProjectiveTrace.presentation_epi
#check ProjectiveTrace.split_factor
#check ProjectiveTrace.measure_detects
#check cartanCoordinates_injective
#check cartanCoordinates_range
#check cartan_rank_of_symmetric

-- Corollary 6.4 for tensor equivalences over any field.
#check HopfIndicator.interleave
#check HopfIndicator.step_mix
#check HopfIndicator.mixed_power
#check HopfIndicator.mixed_trace
#check HopfIndicator.twist
#check HopfIndicator.power_map
#check HopfIndicator.traceIndicator_equiv
#check HopfIndicator.gauge

-- Theorem 4.14 and Corollary 4.15.
#check UnitLifting
#check unitLifting_iff
#check CU
#check cu_iff
#check cu_test
#check HopfIndicator.cosemisimple_test
#check HopfIndicator.unimodular_iff
#check HopfIndicator.coord_unit
#check HopfIndicator.cu_scalar
#check HopfIndicator.cu_rep
#check HopfIndicator.cu_lifting
#check HopfIndicator.cu_gauge
