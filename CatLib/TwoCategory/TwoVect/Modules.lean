/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 17:02:21 +08:00
-/
module

public import CatLib.TwoCategory.TwoVect.Module.Bicategory
public import CatLib.TwoCategory.TwoVect.Module.Lineator

/-! # Module objects over an algebra in 2Vect

`TwoVect.Algebra.moduleBiequivalence` compares internal modules over
an algebra with ordinary linear module categories. The pure-tensor
description of morphisms admits a unique global lineator, as shown by
`TwoVect.InternalModule.lineator_restrict` and
`TwoVect.InternalModule.lineator_unique`.
-/
