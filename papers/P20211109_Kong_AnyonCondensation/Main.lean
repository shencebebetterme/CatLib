/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.FusionCategory.Center.NegativeCondensation
public import CatLib.TensorCategory.Condensation.CentralInduction
public import CatLib.TensorCategory.Condensation.FreeTensor
public import CatLib.TensorCategory.Condensation.LocalCenter

/-! # Anyon condensation and tensor categories

Liang Kong (2021). [Source](https://arxiv.org/abs/1307.8244v7)

Construct the condensed bulk, wall functors and a braided factorization of the wall center.

[Paper 26 · scope and proofs](../../docs/papers/Morita.md#p26)
-/

open CatLib

-- Theorem 2.15 and addendum. Given the algebra, free induction
-- and local modules account for the two bulk factors of the wall center.
#check RightModules.freeMonoidal
#check LocalModules.centerEmbedding
#check CentralCondensation.inductionForgetIso
#check CentralCondensation.negativeCenterFactorization
