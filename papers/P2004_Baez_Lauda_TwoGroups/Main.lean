/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.CategoricalGroupClassification

/-! # Higher-Dimensional Algebra V. 2-Groups

John C. Baez and Aaron D. Lauda (2004). [Source](https://arxiv.org/abs/math/0307200)

Classify categorical groups up to equivalence by their groups, modules and third cohomology classes.

[Paper 42 · scope and proofs](../../docs/papers/Foundations.md#p42)
-/

open CategoryTheory CatLib

#check CategoricalGroup.classification
#check CategoricalGroup.classification_classOf
#check CategoricalGroup.equivalent_iff
