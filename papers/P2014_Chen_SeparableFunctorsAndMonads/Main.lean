/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.TwoCategory.Condensation.Cat

/-! # A note on separable functors and monads

Xiao-Wu Chen (2014). [Source](https://arxiv.org/abs/1403.1332)

Split separable monads in Cat by the free–forgetful adjunction.

[Paper 85 · scope and proofs](../../docs/papers/Higher.md#p85)
-/

open CategoryTheory CatLib CatLib.TwoCategory

#check MonadSeparation.counitSection_counit
#check MonadSeparation.algebraSplitting
#check SeparableMonad.splittingInCat
#check SeparableMonad.separable_iff_splits_in_cat
