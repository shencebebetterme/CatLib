/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.TwoCategory.Structural.Connected.Braided
public import CatLib.TwoCategory.Structural.Connected.Morita
public import CatLib.TwoCategory.Structural.Connected.Presentation
public import CatLib.TwoCategory.Structural.Connected.Separable
public import CatLib.TwoCategory.Structural.Dimension.Basic
public import CatLib.TwoCategory.Structural.Dimension.Bounds
public import CatLib.TwoCategory.Structural.Dimension.Components
public import CatLib.TwoCategory.Structural.Dimension.Examples
public import CatLib.TwoCategory.Structural.Dimension.Fusion
public import CatLib.TwoCategory.Structural.Dimension.Invariance
public import CatLib.TwoCategory.Structural.Dimension.Loop
public import CatLib.TwoCategory.Structural.Dimension.Pointed

/-! # On the Dualizability of Fusion 2-Categories

Thibault D. Décoppet (2023). [Source](https://arxiv.org/abs/2311.16827)

Recognize equivalent condensates via separable loop algebras and compute the Douglas–Reutter dimension componentwise.

[Paper 105 · scope and proofs](../../docs/papers/Structural.md#p105)
-/

open CategoryTheory CatLib CatLib.TwoCategory

#check Condensation.separable
#check Condensation.algebra_separable
#check Condensation.presentation
#check Condensation.equivalent_iff_morita
#check TwoCategory.condenses_iff_separable
#check TwoCategory.loopDim_eq_one_iff
#check TwoCategory.componentDim_componentOf
#check TwoCategory.dimension
#check TwoCategory.dimension_totallyPositive
#check TwoCategory.dimension_eq_zero_iff
#check TwoCategory.dimension_bound
#check TwoCategory.dimension_eq_card_iff_components_twoVect
#check TwoCategory.dimension_eq_sum_components
#check Linked.morita
#check Linked.loopDim_eq
#check Linked.equivalentCenters
#check Biequivalence.dimension_eq
#check Gray.IsFusion.dimension_ne_zero
#check Gray.IsFusion.dimension_of_invertibles
#check Gray.IsFusion.dimension_eq_one_iff_stronglyFusion
#check Gray.IsStronglyFusion.dimension_of_invertibles
#check Gray.IsStronglyFusion.all_invertible_iff
#check ModCat.dimension_eq
#check ModCat.dimension_center
#check ModCat.dimension_twisted
#check ModCat.dimension_graded_mul_twisted
#check GradedTwoVect.dimension_eq
