/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.FusionCategory.Rigidity.ConventionalComplex
public import CatLib.FusionCategory.Rigidity.DavydovYetter

/-! # Davydov–Yetter cohomology and relative homological algebra

Matthieu Faitg, Azat M. Gainutdinov and Christoph Schweigert (2022). [Source](https://arxiv.org/abs/2202.12287v4)

Identify conventional cohomology with a relative Ext model for fusion sources.

[Paper 35 · scope and proofs](../../docs/papers/Fusion.md#p35)
-/

open CatLib CatLib.DavydovYetter

-- Theorem 1 and Corollary 4.7 in the fusion-source case, via a relative
-- injective resolution split by forgetting the half-braiding.
#check forgetSplitting
#check injective_term
#check Multilinear.comparisonIso
#check Multilinear.cohomologyEquiv
