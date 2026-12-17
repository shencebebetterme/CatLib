/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.TwoCategory.Adjoints
public import CatLib.TwoCategory.Rewriting
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-! # Review of the elements of 2-categories

G. M. Kelly and Ross Street (1974). [Source](https://doi.org/10.1007/BFb0063101)

Paste mates horizontally and vertically, and transfer linear combinations across adjunctions.

[Paper 82 · scope and proofs](../../docs/papers/Higher.md#p82)
-/

open CategoryTheory CatLib CatLib.TwoCategory

#check Bicategory.mateEquiv_hcomp
#check Bicategory.mateEquiv_vcomp
#check rightAdjointIso_trans
#check horizontal_comp
#check mateLinearEquiv
