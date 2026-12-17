/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.Classification.RankTwo.Center.CenterBraiding
public import CatLib.Classification.RankTwo.MainTheorem
public import CatLib.Models.RankTwo.Realizations

/-! # Fusion categories of rank 2

Viktor Ostrik (2002). [Source](https://arxiv.org/abs/math/0203255v1)

The nonunit generator squares to 1 or 1 + X. Both rings have tensor realizations.

[Paper 51 · scope and proofs](../../docs/papers/Classification.md#p51)
-/

open CatLib

-- Corollary 2.1 and Theorem 2.1. The two surviving based rings
-- are realized by parity-graded spaces and the Fibonacci category.
#check RankTwo.Presentation.exists_braiding_of_positive
#check RankTwo.Presentation.coefficient_le_one
#check RankTwo.classification
#check RankTwo.parity_realization
#check RankTwo.fibonacci_realization
