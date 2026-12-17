/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.TwoCategory.Gray.Coherent
public import CatLib.TwoCategory.Gray.Delooping

/-! # The periodic table of n-categories for low dimensions II. Degenerate tricategories

Eugenia Cheng and Nick Gurski (2007). [Source](https://arxiv.org/abs/0706.2307)

Deloop a braided category and recover its original braiding.

[Paper 90 · scope and proofs](../../docs/papers/Higher.md#p90)
-/

open CategoryTheory CatLib CatLib.TwoCategory

#check Gray.Braided.unitTensor
#check Gray.Braided.coherent
#check Gray.Braided.crossing_eq
#check Gray.Braided.comparisonBraided
