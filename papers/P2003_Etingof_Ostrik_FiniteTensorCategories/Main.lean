/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.TensorCategory.RegularImage
public import CatLib.TensorCategory.RegularImageConsequences

/-! # Finite tensor categories

Pavel Etingof and Victor Ostrik (2003). [Source](https://arxiv.org/abs/math/0301027v2)

Preserve projectives under dominant quasi-tensor functors and compute the image of the regular object.

[Paper 45 · scope and proofs](../../docs/papers/Foundations.md#p45)
-/

open CategoryTheory CatLib

#check QuasiTensorStructure.preservesProjectives_of_dominant
#check QuasiTensorStructure.regularObjectImage
#check QuasiTensorStructure.dimensionRatio_nat
#check QuasiTensorStructure.map_integralRegularObject
