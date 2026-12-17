/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.Classification.RankTwo.ModularMatrix

/-! # On classification of modular tensor categories

Eric Rowell, Richard Stong and Zhenghan Wang (2007). [Source](https://arxiv.org/abs/0712.1377v4)

Determine the rank-two Hopf-link matrix, including both possible equations for the nonunit dimension.

[Paper 57 · scope and proofs](../../docs/papers/Classification.md#p57)
-/

open CatLib

-- Theorem 3.1 for realized matrices in the positive Hopf-link convention.
#check RankTwo.Presentation.diagonal_of_modular
#check RankTwo.modular_matrix
