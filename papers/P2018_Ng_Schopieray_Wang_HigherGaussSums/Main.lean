/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.Modular.HigherGaussGalois

/-! # Higher Gauss sums of modular categories

Siu-Hung Ng, Andrew Schopieray and Yilong Wang (2018). [Source](https://arxiv.org/abs/1812.11234v2)

Prove the Galois formula for higher Gauss sums in nonnegative degrees and nonvanishing at indices coprime to the twist level.

[Paper 69 · scope and proofs](../../docs/papers/Topology.md#p69)
-/

open CatLib CatLib.FusionCenter

-- Theorem 4.1, equation (4.10), nonnegative indices and nonvanishing.
#check galois_normalized_weight
#check higherGaussSum_galois
#check higherGaussSum_ne_zero_of_coprime
