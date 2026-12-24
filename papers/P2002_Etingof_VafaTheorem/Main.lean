/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.Modular.VafaCentralChargeBound
public import CatLib.Modular.VafaDimensionBound
public import CatLib.TensorCategory.Ribbon.Vafa.Torsion
public import CatLib.HopfAlgebra.QuasiExponent.Categorical

/-! # On Vafa's theorem for tensor categories

Pavel Etingof (2002). [Source](https://arxiv.org/abs/math/0207007v1)

Prove quasi-unipotence of the Casimir and double braiding, and bound modular twist periods by the global dimension.

[Paper 05 · scope and proofs](../../docs/papers/Modular.md#p05)
-/

open CatLib CatLib.FusionCenter

-- Theorem 4.1, including the mate description in equation (1).
#check casimir_mate
#check casimir_tensor
#check isOfFinOrder_of_log_eq_zero
#check Vafa.simple_of_eigenvalue
#check Vafa.weight_bound
#check Vafa.Lower.square
#check Vafa.scalar_torsion
#check HasFiniteLength.central_unipotent
#check Vafa.casimir_unipotent
#check Vafa.monodromy_unipotent
#check Vafa.quasi_unipotent

-- Theorem 5.1 and the multiplicative form of Corollary 5.2. The twist
-- period divides `δ ^ 5` among algebraic integers, where `δ ^ 2 = D`.
#check Vafa.twistUnit_isOfFinOrder
#check modular_twistPeriod_divides_five_halves
#check centralChargeOrder_divides_five_halves

-- Section 6, including Propositions 6.1 and 6.3.
#check BraidingPeriod.of_separator
#check BraidingPeriod.uniform_iff
#check BraidingPeriod.leastPeriod_spec
#check quasiExponent_spec
#check QuasiExponent.categorical
#check quasiExponent_center
#check quasiExponent_dual
#check multifusionCategory_center
#check monodromy_period
#check quasiExponent_semisimple
