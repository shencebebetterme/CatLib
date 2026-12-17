/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.DoubleSubcategoryClassification
public import CatLib.Models.GradedVec.Twist.DoubleSubcategoryOrder

/-! # Fusion subcategories of representation categories of twisted quantum doubles of finite groups

Deepak Naidu, Dmitri Nikshych and Sarah Witherspoon (2009). [Source](https://arxiv.org/abs/0810.0032v2)

Classify fusion subcategories of twisted doubles and compute inclusions and centralizers.

[Paper 24 · scope and proofs](../../docs/papers/Morita.md#p24)
-/

open CatLib

-- Theorem 5.11, Lemma 5.10, Propositions 6.1 and 6.5(i).
-- A triple `(K,H,B)` describes the fluxes, scalar subgroup and scalar action.
-- Centralization swaps `K` and `H` and takes the inverse transpose of `B`.
#check TwistedDouble.subcategoryClassification
#check TwistedDouble.subcategoryClassification_iff
#check TwistedDouble.subcategoryClassification_centralizer
#check TwistedDouble.subcategoryClassification_le_iff
#check TwistedDouble.subcategoryClassification_symmetric_iff
