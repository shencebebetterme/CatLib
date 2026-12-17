/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 00:22:37 +08:00
-/
module

public import CatLib.FusionCategory.Witt.IntegralPrimePower
public import CatLib.FusionCategory.Deligne.BraidedFactorization
public import CatLib.FusionCategory.Grading.HallReduction

/-! # Group-theoretical properties of nilpotent modular categories

Vladimir Drinfeld, Shlomo Gelaki, Dmitri Nikshych and Victor Ostrik,
[arXiv:0704.0195v2](https://arxiv.org/abs/0704.0195v2).
-/

open CatLib CatLib.ClosedSimpleClasses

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
