/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.TwoCategory.Condensation.Basic
public import CatLib.TwoCategory.Condensation.Induced
public import CatLib.TwoCategory.Condensation.Splitting

/-! # Condensations in higher categories

Davide Gaiotto and Theo Johnson-Freyd (2019). [Source](https://arxiv.org/abs/1905.09566)

Compose 2-condensations and split their induced nonunital monads.

[Paper 86 · scope and proofs](../../docs/papers/Higher.md#p86)
-/

open CategoryTheory CatLib CatLib.TwoCategory

#check coassoc_of_frobenius
#check Condensation.comp
#check Condensation.toCondensationMonad
#check Condensation.splitting
#check IsCondensationComplete.separable_iff_splits
