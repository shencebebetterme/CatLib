/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.Classification.RankThree.Consequences
public import CatLib.Classification.RankThree.MainTheorem

/-! # Pivotal fusion categories of rank 3

Victor Ostrik (2013). [Source](https://arxiv.org/abs/1309.4822v1)

Every complex rank-three fusion category admits a spherical structure and realizes one of five based rings.

[Paper 52 · scope and proofs](../../docs/papers/Classification.md#p52)
-/

open CatLib

-- Theorem 1.1 at the level of based rings. Sphericality is deduced
-- for the given category and every row has a unitary realization.
#check RankThree.theorem_1_1
#check RankThree.categorification_iff_globalFPDim_eq
#check RankThree.fusionMultiplicity_le_two
