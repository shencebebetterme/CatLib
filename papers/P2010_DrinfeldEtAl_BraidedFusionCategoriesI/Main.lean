/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.FusionCategory.Witt.PointedCenterCriterion

/-! # On braided fusion categories I

Vladimir Drinfeld, Shlomo Gelaki, Dmitri Nikshych and Victor Ostrik (2010). [Source](https://arxiv.org/abs/0906.0620v3)

Recognize pointed centers by a self-centralizing Tannakian subcategory.

[Paper 22 · scope and proofs](../../docs/papers/Morita.md#p22)
-/

open CatLib

-- Theorem 4.64. A self-centralizing copy of `Rep(G)` detects exactly
-- the braided centers of pointed fusion categories.
#check lagrangianRepresentation_iff_pointedCenter
