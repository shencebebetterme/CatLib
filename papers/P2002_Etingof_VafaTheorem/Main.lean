/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.Modular.VafaCentralChargeBound
public import CatLib.Modular.VafaDimensionBound
public import CatLib.TensorCategory.Ribbon.Vafa.Torsion

/-! # On Vafa's theorem for tensor categories

Pavel Etingof (2002). [Source](https://arxiv.org/abs/math/0207007v1)

Bound the twist period by a divisibility relation involving the global dimension.

[Paper 05 · scope and proofs](../../docs/papers/Modular.md#p05)
-/

open CatLib CatLib.FusionCenter

-- Theorem 5.1 and the multiplicative form of Corollary 5.2. The twist
-- period divides `δ ^ 5` among algebraic integers, where `δ ^ 2 = D`.
#check Vafa.twistUnit_isOfFinOrder
#check modular_twistPeriod_divides_five_halves
#check centralChargeOrder_divides_five_halves
