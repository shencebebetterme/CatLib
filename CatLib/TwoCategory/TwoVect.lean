/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 16:07:04 +08:00
-/
module

public import CatLib.TwoCategory.TwoVect.Rank
public import CatLib.TwoCategory.TwoVect.Sums

/-! # The bicategory of finite semisimple linear categories

* `Basic` and `Adjoints` give the strict, locally linear bicategory
  with both adjoints over any field.
* `Deligne` realizes products of split objects and tensors of 1-cells.
* `Components`, `Evaluation` and `Matrix` identify the hom categories
  of split objects with matrices of finite-dimensional vector spaces.
* `Rank` classifies objects up to equivalence over algebraically closed
  fields and characterizes the unique simple object up to equivalence.
* `Sums` gives the two universal properties of direct sums, decomposition
  into copies of Vect, and the characterization of generators by positive rank.
-/
