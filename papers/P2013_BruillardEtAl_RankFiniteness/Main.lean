/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.Cauchy
public import CatLib.FusionCategory.Finiteness.RankFiniteness

/-! # Rank-finiteness for modular categories

Paul Bruillard, Siu-Hung Ng, Eric C. Rowell and Zhenghan Wang (2013). [Source](https://arxiv.org/abs/1310.7050v3)

Prove the categorical Cauchy theorem and finiteness at bounded rank up to complex ribbon equivalence.

[Paper 13 · scope and proofs](../../docs/papers/Modular.md#p13)
-/

open CatLib CatLib.FusionCenter

-- Theorems 3.9 and 3.1. The prime ideals containing the global dimension
-- are those containing the exponent. Rank bounds give finitely many
-- classes up to linear ribbon equivalence, forgetting the numbering.
#check categoricalCauchy_cyclotomic
#check ModularRankModel.finite
#check finite_modular_family_of_rank_le
