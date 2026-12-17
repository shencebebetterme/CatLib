/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.Classification.RankFour.DualPairTables
public import CatLib.FusionCategory.Grothendieck.NearGroup

/-! # Near-group categories

Jacob Siehler (2002). [Source](https://arxiv.org/abs/math/0209073)

Derive the near-group fusion rule and prove the positive-multiplicity order bound for C₃.

[Paper 54 · scope and proofs](../../docs/papers/Classification.md#p54)
-/

open CatLib

-- The square of the extra simple for an arbitrary group of labels.
-- Theorem 1.1 on the order of the group is verified here for C₃.
#check category_nearGroup_square
#check RankFour.nearGroupC3_order_control
