/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 02:57:54 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.LagrangianRealization

/-! # Third Cohomology and Fusion Categories

Alexei Davydov and Darren Simmons, [arXiv:1704.02401v2](https://arxiv.org/abs/1704.02401v2).
-/

open CatLib

-- Proposition 2.2.1 and equation (7).
#check FusionCenter.invertible_iff
#check CentralLine
#check CentralLine.obj
#check CentralLine.acts
#check CentralLine.invertible
#check CentralLine.eq_of_iso
#check CentralLine.exists_of_invertible
#check CentralLine.mulEquiv
#check CentralLine.z_mul
#check CentralLine.c_mul

-- Remark 2.2.2 and Corollary 2.2.3.
#check CentralLine.degree
#check CentralLine.mem_range
#check CentralLine.kernelEquiv
#check CentralLine.card_units
#check CentralLine.card_units_mul_index
#check IsSoft
#check CentralLine.full_range_iff
#check CentralLine.pointed_iff

-- Lemma 2.2.4 and Theorem 2.2.5 in the twisted-center presentation.
#check alternatingForms
#check alt₃_formula
#check IsAssociatorCocycle.soft_iff
#check IsAssociatorCocycle.alternating_congr
#check ScalarH3.alternation
#check ScalarH3.alternation_class
#check ScalarH3.mem_soft
#check ScalarH3.exists_lift
#check ScalarH3.alternation_surjective
#check ScalarH3.mem_soft_iff_pointed
#check ScalarH3.quotientEquiv

-- Section 3.1. Self-crossing, quadratic forms and the trace theorem.
#check AbelianThreeCocycle.Laws.preMetricForm
#check AbelianThreeCocycle.traceEquiv
#check AbelianThreeCocycle.braided_equivalent_iff_isometry
#check CentralLine.self_scalar

-- Section 3.2. The kernel is marked by the dual of B.
#check LagrangianExtension
#check LagrangianExtension.Equivalent
#check LagrangianExtension.card_ker
#check LagrangianExtension.kernelEquiv
#check LagrangianExtension.mark
#check LagrangianExtension.mark_injective
#check LagrangianExtension.mark_range
#check LagrangianExtension.mark_value
#check LagrangianExtension.mem_fiber_iff
#check LagrangianExtension.contraction_kernel
#check CentralLine.combine_mul
#check CentralLine.combine_surjective
#check LagrangianExtension.contraction

-- Corollary 3.2.3. The two constructions are inverse on marked classes.
#check CentralLine.metric
#check CentralLine.extension
#check CentralLine.realizes
#check LagrangianExtension.exists_twist
#check LagrangianExtension.invariant_eq
#check LagrangianExtension.equivalent_extension
#check LagrangianExtension.invariant_iff
#check LagrangianExtension.softEquiv
#check LagrangianExtension.exact_sequence
#check LagrangianExtension.braided_center

-- Appendix A. Cochain descent along an isotropic subgroup.
#check AbelianThreeCocycle.Representatives.adapted
#check AbelianThreeCocycle.QuotientTwist
#check AbelianThreeCocycle.QuotientTwist.exists_of_isotropic
#check AbelianThreeCocycle.QuotientTwist.soft
#check AbelianThreeCocycle.QuotientTwist.descend_gauge
#check AbelianThreeCocycle.QuotientTwist.unique
