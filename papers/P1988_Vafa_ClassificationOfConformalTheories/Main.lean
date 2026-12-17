/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.Modular.GaussSumTorsion
public import CatLib.TensorCategory.Ribbon.Vafa.Torsion

/-! # Toward classification of conformal theories

Cumrun Vafa (1988). [Source](https://doi.org/10.1016/0370-2693(88)91603-6)

Prove finite order of simple twists and, in the modular case, of the multiplicative central charge.

[Paper 02 · scope and proofs](../../docs/papers/Modular.md#p02)
-/

open CatLib CatLib.FusionCenter

-- The twist on each simple has finite order. So does the normalized Gauss sum.
#check Vafa.simpleTwist_isOfFinOrder
#check normalizedGaussSum_isOfFinOrder
