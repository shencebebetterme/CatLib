/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.FusionCategory.Symmetric.Deligne
public import CatLib.FusionCategory.Symmetric.NaturalDimension

/-! # Catégories tannakiennes

Pierre Deligne (1990). [Source](https://www.math.columbia.edu/~dejong/tannakian/Deligne-Categories-tannakiennes.pdf#page=55)

Equate the fiber functor, natural dimension and exterior-power criteria in the complex symmetric fusion case.

[Paper 44 · scope and proofs](../../docs/papers/Foundations.md#p44)
-/

open CategoryTheory CatLib

#check IsPositiveSymmetric.isTannakian
#check isTannakian_iff_positive
#check isZero_exteriorPower_iff_lt
#check symmetricDimension_nat_iff_exists_isZero_exteriorPower
#check isTannakian_iff_simple_symmetricDimension_nat
#check isTannakian_iff_symmetricDimension_nat
#check isTannakian_iff_exists_isZero_exteriorPower
