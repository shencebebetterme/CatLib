/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 00:22:40 +08:00
-/
import CatLib.FusionCategory.Witt.PrimePowerDouble
import CatLib.FusionCategory.Witt.IntegralPrimePower
import CatLib.FusionCategory.Witt.GroupTheoreticalCriterion
import CatLib.FusionCategory.Deligne.BraidedFactorization
import CatLib.FusionCategory.Grading.NilpotentDimensions
import CatLib.FusionCategory.Witt.PrimePowerDoubleTransfer

/-! # Group-theoretical properties of nilpotent modular categories

Vladimir Drinfeld, Shlomo Gelaki, Dmitri Nikshych and Victor Ostrik,
[arXiv:0704.0195v2](https://arxiv.org/abs/0704.0195v2).
-/

open CatLib CatLib.ClosedSimpleClasses

-- Corollary 4.14.
#print axioms centralizer_labels
#print axioms FusionCenter.firstProjection
#print axioms FusionCenter.mem_first
#print axioms FusionCenter.centralizes_pair_label
#print axioms FusionCenter.positive_in_centralizer
#print axioms FusionCenter.positive_label
#print axioms FusionCenter.positive_slice
#print axioms FusionCenter.symmetric_slice
#print axioms groupTheoretical_iff_integral_symmetric

-- Proposition 6.1 and Corollary 6.2.
#print axioms adjoint_centralizer_le_of_maximal_symmetric
#print axioms centralizerGrading_of_maximal_symmetric
#print axioms groupTheoretical_of_adjoint_centralizer_le
#print axioms groupTheoretical_of_integral_nilpotent_braided

-- Theorem 1.5, Corollaries 6.7 and 6.8.
#print axioms groupTheoretical_of_integral_nilpotent_center
#print axioms groupTheoretical_of_integral_primePower_over
#print axioms groupTheoretical_of_integral_primePower

-- Theorems 1.1, 6.10 and 6.12. Order, centralization and uniqueness.
#print axioms relativeIndex_integral
#print axioms natOrder_cast
#print axioms natOrder_pos
#print axioms natOrder_strictMono
#print axioms natOrder_dvd
#print axioms natOrder_one
#print axioms order_join
#print axioms order_centralizer
#print axioms dvd_mul_centralizer_inf
#print axioms le_centralizer_of_coprime
#print axioms inf_of_coprime
#print axioms order_sup_of_coprime
#print axioms le_of_coprime_index
#print axioms hall_unique
#print axioms hall_sup
#print axioms hall_factorization
#print axioms ExactFactorization.labelEquiv
#print axioms ExactFactorization.braidedEquivalence

-- Reduction of existence to a complement for a transparent Hall subcategory.
#print axioms upperCentral_obj
#print axioms nilpotent_subcategory
#print axioms exists_prime_index
#print axioms hasHallFactors_of_intrinsic
#print axioms hall_complement
#print axioms hall_reduction

-- Prime-order transparent complements in the induction step.
#print axioms Intertwines.iterate
#print axioms iterate_constituent
#print axioms orbit_period
#print axioms translate_intertwines
#print axioms fixed_of_coprime_orbit
#print axioms exists_fixed_of_mixed_square
#print axioms fixed_on_join_orbit
#print axioms universal_neutral_le
#print axioms degree_order_sum
#print axioms exists_fixed_component
#print axioms no_fixed_square_split
#print axioms order_of_grading
#print axioms exists_of_universal_index
#print axioms prime_complement
#print axioms prime_square_dvd_of_isotypic
#print axioms tensor_stabilizer_isotypic
#print axioms prime_square_of_stabilizer
#print axioms prime_le_stabilizer
#print axioms positive_of_stabilizer
#print axioms exists_regular_algebra
#print axioms transparent_prime_complement

-- The composite-order case and the Sylow decomposition, Theorems 1.1, 6.10 and 6.12.
#print axioms adjoint_lt
#print axioms pointed_of_prime_order
#print axioms exists_proper_tannakian
#print axioms exists_transparent_representation
#print axioms EquivariantObject.fpDim_stable
#print axioms IsNilpotentFusion.of_dominant
#print axioms hall_invariant
#print axioms hall_equivariant
#print axioms Deequivariantization.nilpotent_modules
#print axioms Deequivariantization.dim_modules
#print axioms Deequivariantization.lift_hall
#print axioms HallBelow.proper
#print axioms HallBelow.composite
#print axioms HallBelow.step
#print axioms hallBelow_all
#print axioms hall_existence
#print axioms sylow_order
#print axioms le_sylow
#print axioms sylow_unique
#print axioms sylow_coprime
#print axioms sylow_sup
#print axioms sylow_rest_order
#print axioms sylow_factorization
#print axioms sylowEquivalence

-- Corollary 6.13.
#print axioms simple_square_dvd_square
#print axioms simple_square_dvd_square_over
#print axioms two_power_simple_dimension
#print axioms IsNilpotentFusion.simple_dimension

-- The pointed complement and prime-power criteria, Theorems 1.2 and 1.3.
#print axioms IsNilpotentFusion.of_embedding
#print axioms adjoint_centralizer_le
#print axioms adjoint_iterate_centralizes
#print axioms nilpotent_of_selfCentralizing
#print axioms TwistedGradedVec.nilpotent_center_iff
#print axioms Witt.Product.integral
#print axioms Witt.Product.nilpotent_left
#print axioms Witt.IsTwistedDouble
#print axioms Witt.IsTwistedDouble.nilpotent_iff
#print axioms Witt.IsTwistedDouble.dimension
#print axioms Witt.IsTwistedDouble.integral
#print axioms Witt.IsTwistedDouble.isCenter
#print axioms Witt.IsCenter.nilpotent_double
#print axioms Witt.nilpotent_iff_pointed_complement
#print axioms Witt.Reduces.dimension_factor
#print axioms Witt.Reduces.square_prime_power
#print axioms CyclotomicProjection.trace_nonpos
#print axioms CyclotomicProjection.exists_one
#print axioms ClosedSimpleClasses.exists_tannakian_of_self
#print axioms Witt.pointed_twist_power
#print axioms Witt.anisotropic_boson
#print axioms Witt.anisotropic_pointed_charge_one
#print axioms Witt.integral_positive
#print axioms Witt.class_zero_of_prime_power_charge_one
#print axioms Witt.prime_power_double_iff
#print axioms Witt.p_group_double_iff

-- Theorem 1.3 over the ground field.
#print axioms CommonBraidedForm.symm
#print axioms CommonBraidedForm.tannakian_pull
#print axioms CommonBraidedForm.lagrangian_pull
#print axioms CommonBraidedForm.lagrangian_iff
#print axioms IntegralPerronRibbon
#print axioms IsIntegralFusion.perronRibbon
#print axioms FusionCenter.PositiveRibbon.integralPerron
#print axioms BraidedBaseChange.gauss_term
#print axioms CommonBraidedForm.gauss_nat_iff
#print axioms Witt.twistedDouble_order_iff
#print axioms Witt.charge_one_iff_gauss_nat
#print axioms Witt.prime_power_double_iff_over
#print axioms Witt.p_group_double_iff_over
