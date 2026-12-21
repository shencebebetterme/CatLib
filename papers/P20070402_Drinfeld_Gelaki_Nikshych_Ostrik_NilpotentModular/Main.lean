/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 00:22:37 +08:00
-/
module

public import CatLib.FusionCategory.Witt.PrimePowerDouble
public import CatLib.FusionCategory.Witt.IntegralPrimePower
public import CatLib.FusionCategory.Witt.GroupTheoreticalCriterion
public import CatLib.FusionCategory.Deligne.BraidedFactorization
public import CatLib.FusionCategory.Grading.NilpotentDimensions
public import CatLib.FusionCategory.Witt.PrimePowerDoubleTransfer

/-! # Group-theoretical properties of nilpotent modular categories

Vladimir Drinfeld, Shlomo Gelaki, Dmitri Nikshych and Victor Ostrik,
[arXiv:0704.0195v2](https://arxiv.org/abs/0704.0195v2).
-/

open CatLib CatLib.ClosedSimpleClasses

-- Corollary 4.14.
#check centralizer_labels
#check FusionCenter.firstProjection
#check FusionCenter.mem_first
#check FusionCenter.centralizes_pair_label
#check FusionCenter.positive_in_centralizer
#check FusionCenter.positive_label
#check FusionCenter.positive_slice
#check FusionCenter.symmetric_slice
#check groupTheoretical_iff_integral_symmetric

-- Proposition 6.1 and Corollary 6.2.
#check adjoint_centralizer_le_of_maximal_symmetric
#check centralizerGrading_of_maximal_symmetric
#check groupTheoretical_of_adjoint_centralizer_le
#check groupTheoretical_of_integral_nilpotent_braided

-- Theorem 1.5, Corollaries 6.7 and 6.8.
#check groupTheoretical_of_integral_nilpotent_center
#check groupTheoretical_of_integral_primePower_over
#check groupTheoretical_of_integral_primePower

-- Theorems 1.1, 6.10 and 6.12. Order, centralization and uniqueness.
#check relativeIndex_integral
#check natOrder_cast
#check natOrder_pos
#check natOrder_strictMono
#check natOrder_dvd
#check natOrder_one
#check order_join
#check order_centralizer
#check dvd_mul_centralizer_inf
#check le_centralizer_of_coprime
#check inf_of_coprime
#check order_sup_of_coprime
#check le_of_coprime_index
#check hall_unique
#check hall_sup
#check hall_factorization
#check ExactFactorization.labelEquiv
#check ExactFactorization.braidedEquivalence

-- Reduction of existence to a complement for a transparent Hall subcategory.
#check upperCentral_obj
#check nilpotent_subcategory
#check exists_prime_index
#check hasHallFactors_of_intrinsic
#check hall_complement
#check hall_reduction

-- Prime-order transparent complements in the induction step.
#check Intertwines.iterate
#check iterate_constituent
#check orbit_period
#check translate_intertwines
#check fixed_of_coprime_orbit
#check exists_fixed_of_mixed_square
#check fixed_on_join_orbit
#check universal_neutral_le
#check degree_order_sum
#check exists_fixed_component
#check no_fixed_square_split
#check order_of_grading
#check exists_of_universal_index
#check prime_complement
#check prime_square_dvd_of_isotypic
#check tensor_stabilizer_isotypic
#check prime_square_of_stabilizer
#check prime_le_stabilizer
#check positive_of_stabilizer
#check exists_regular_algebra
#check transparent_prime_complement

-- The composite-order case and the Sylow decomposition, Theorems 1.1, 6.10 and 6.12.
#check adjoint_lt
#check pointed_of_prime_order
#check exists_proper_tannakian
#check exists_transparent_representation
#check EquivariantObject.fpDim_stable
#check IsNilpotentFusion.of_dominant
#check hall_invariant
#check hall_equivariant
#check Deequivariantization.nilpotent_modules
#check Deequivariantization.dim_modules
#check Deequivariantization.lift_hall
#check HallBelow.proper
#check HallBelow.composite
#check HallBelow.step
#check hallBelow_all
#check hall_existence
#check sylow_order
#check le_sylow
#check sylow_unique
#check sylow_coprime
#check sylow_sup
#check sylow_rest_order
#check sylow_factorization
#check sylowEquivalence

-- Corollary 6.13.
#check simple_square_dvd_square
#check simple_square_dvd_square_over
#check two_power_simple_dimension
#check IsNilpotentFusion.simple_dimension

-- The pointed complement and prime-power criteria, Theorems 1.2 and 1.3.
#check IsNilpotentFusion.of_embedding
#check adjoint_centralizer_le
#check adjoint_iterate_centralizes
#check nilpotent_of_selfCentralizing
#check TwistedGradedVec.nilpotent_center_iff
#check Witt.Product.integral
#check Witt.Product.nilpotent_left
#check Witt.IsTwistedDouble
#check Witt.IsTwistedDouble.nilpotent_iff
#check Witt.IsTwistedDouble.dimension
#check Witt.IsTwistedDouble.integral
#check Witt.IsTwistedDouble.isCenter
#check Witt.IsCenter.nilpotent_double
#check Witt.nilpotent_iff_pointed_complement
#check Witt.Reduces.dimension_factor
#check Witt.Reduces.square_prime_power
#check CyclotomicProjection.trace_nonpos
#check CyclotomicProjection.exists_one
#check ClosedSimpleClasses.exists_tannakian_of_self
#check Witt.pointed_twist_power
#check Witt.anisotropic_boson
#check Witt.anisotropic_pointed_charge_one
#check Witt.integral_positive
#check Witt.class_zero_of_prime_power_charge_one
#check Witt.prime_power_double_iff
#check Witt.p_group_double_iff

-- Theorem 1.3 over the ground field.
#check CommonBraidedForm.symm
#check CommonBraidedForm.tannakian_pull
#check CommonBraidedForm.lagrangian_pull
#check CommonBraidedForm.lagrangian_iff
#check IntegralPerronRibbon
#check IsIntegralFusion.perronRibbon
#check FusionCenter.PositiveRibbon.integralPerron
#check BraidedBaseChange.gauss_term
#check CommonBraidedForm.gauss_nat_iff
#check Witt.twistedDouble_order_iff
#check Witt.charge_one_iff_gauss_nat
#check Witt.prime_power_double_iff_over
#check Witt.p_group_double_iff_over
