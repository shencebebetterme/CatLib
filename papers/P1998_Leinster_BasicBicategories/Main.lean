/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.TwoCategory.StrictTarget
public import CatLib.TwoCategory.Strictification
public import CatLib.TwoCategory.Universal
public import CatLib.TwoCategory.Yoneda

/-! # Basic Bicategories

Tom Leinster (1998). [Source](https://arxiv.org/abs/math/9810017)

Prove bicategorical Yoneda and strictify by the image of the representables.

[Paper 83 · scope and proofs](../../docs/papers/Higher.md#p83)
-/

open CategoryTheory CatLib CatLib.TwoCategory

#check Yoneda.equivalence
#check Yoneda.locallyEquivalent
#check Biuniversal.uniqueCell
#check Biuniversal.unique
#check strictPseudofunctors
#check strictification_strict
#check strictification
