/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.TwoCategory.Single
public import Mathlib.CategoryTheory.Bicategory.SingleObj

/-! # Introduction to bicategories

Jean Bénabou (1967). [Source](https://doi.org/10.1007/BFb0074299)

Turn a monoidal category into a one-object bicategory and identify adjoints with duals.

[Paper 81 · scope and proofs](../../docs/papers/Higher.md#p81)
-/

open CategoryTheory CatLib CatLib.TwoCategory

#check MonoidalSingleObj.endMonoidalStarFunctorEquivalence
#check singlePairing
#check single_hasAdjoints_iff
#check singleLocallyFinite
