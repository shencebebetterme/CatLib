/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 00:22:40 +08:00
-/
import CatLib.FusionCategory.Witt.IntegralPrimePower
import CatLib.FusionCategory.Deligne.BraidedFactorization
import CatLib.FusionCategory.Grading.HallReduction

/-! # Group-theoretical properties of nilpotent modular categories

Vladimir Drinfeld, Shlomo Gelaki, Dmitri Nikshych and Victor Ostrik,
[arXiv:0704.0195v2](https://arxiv.org/abs/0704.0195v2).
-/

open CatLib CatLib.ClosedSimpleClasses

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
