/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.TwoCategory.Gray.EckmannHilton
public import CatLib.TwoCategory.Gray.Monoid

/-! # Weak units and homotopy 3-types

André Joyal and Joachim Kock (2006). [Source](https://arxiv.org/abs/math/0602084)

Construct the braiding on unit endomorphisms from interchange and unit comparisons.

[Paper 89 · scope and proofs](../../docs/papers/Higher.md#p89)
-/

open CategoryTheory CatLib CatLib.TwoCategory

#check Gray.UnitTensor.braided
#check Gray.UnitTensor.braiding_eq
#check Gray.MonoidStructure.braided
