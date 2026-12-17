/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.Classification.RankFour.DualPairFamilies
public import CatLib.Classification.RankFour.DualPairSpherical
public import CatLib.Classification.RankFour.DualPairTables
public import CatLib.Classification.RankFour.NearGroupBound
public import CatLib.Classification.RankFour.SFamilyClassification

/-! # Pseudo-unitary non-self-dual fusion categories of rank 4

Hannah K. Larson (2014). [Source](https://arxiv.org/abs/1401.1879v2)

One nontrivial dual pair leaves six possible rank-four multiplication tables, even without pseudo-unitarity.

[Paper 53 · scope and proofs](../../docs/papers/Classification.md#p53)
-/

open CatLib

-- Theorem 1.1. Fixing the ordering (unit, self-dual, dual pair)
-- gives the two lists even without a pseudo-unitarity assumption.
#check RankFour.nonselfdual_spherical
#check RankFour.DualPairCover.two_families
#check RankFour.nearGroup_parameter
#check RankFour.SFamily.parameter_le_one
#check RankFour.dualPair_tables
