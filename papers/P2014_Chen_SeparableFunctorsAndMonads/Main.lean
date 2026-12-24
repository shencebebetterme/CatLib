/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.TensorCategory.Equivariantization.Separable

/-! # A note on separable functors and monads

Xiao-Wu Chen (2014). [Source](https://arxiv.org/abs/1403.1332)

Characterize separable right adjoints by monadicity up to retracts and prove strict monadicity of equivariantization.

[Paper 85 · scope and proofs](../../docs/papers/Higher.md#p85)
-/

open CategoryTheory CatLib CatLib.TwoCategory

#check MonadSeparation.counitSection_counit
#check MonadSeparation.algebraSplitting
#check SeparableMonad.splittingInCat
#check SeparableMonad.separable_iff_splits_in_cat
#check FunctorSeparation
#check FunctorSeparation.iff_counit
#check FunctorSeparation.iff_retract
#check FunctorSeparation.monad
#check FunctorSeparation.iff_forget
#check bijective_on_retracts
#check karoubiEquivalence_iff
#check equivalence_iff_karoubi
#check FunctorSeparation.iff_comparison
#check FunctorSeparation.iff_monadic
#check EquivariantObject.strict_comparison
#check EquivariantObject.OrbitCoproduct.strictly_monadic
#check EquivariantObject.average_order
#check EquivariantObject.separable_orbit
