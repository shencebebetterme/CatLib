/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.UnitComparison
public import CatLib.CategoryTheory.Monoidal.UnitUniqueness

/-! # Elementary remarks on units in monoidal categories

Joachim Kock (2006). [Source](https://arxiv.org/abs/math/0507349)

Compare cancellable units and recover the unique unit map compatible with a tensorator.

[Paper 40 · scope and proofs](../../docs/papers/Foundations.md#p40)
-/

open CategoryTheory CatLib

#check existsUnique_unit_comparison
#check existsUnique_unitIso
#check existsUnique_tensorator_unit
