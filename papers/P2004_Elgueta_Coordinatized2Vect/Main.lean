/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.TwoCategory.TwoVect.Components
public import CatLib.TwoCategory.TwoVect.Deligne
public import CatLib.TwoCategory.TwoVect.Matrix
public import CatLib.TwoCategory.TwoVect.Rank
public import CatLib.TwoCategory.TwoVect.Sums

/-! # A strict totally coordinatized version of Kapranov and Voevodsky’s 2-category 2Vect

Josep Elgueta (2004). [Source](https://arxiv.org/abs/math/0406475)

Compute hom categories by matrices and decompose a 2-vector space into copies of Vect.

[Paper 84 · scope and proofs](../../docs/papers/Higher.md#p84)
-/

open CategoryTheory CatLib CatLib.TwoCategory

#check TwoVect.components
#check TwoVect.matrixEquivalence
#check TwoVect.rank_hom
#check TwoVect.equivalent_iff_rank_eq
#check TwoVect.copies_vect_iff
#check TwoVect.decomposition
#check TwoVect.tensorHomEquivalence
