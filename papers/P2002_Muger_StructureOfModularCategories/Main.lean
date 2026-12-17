/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.NondegenerateCategorical
public import CatLib.FusionCategory.MugerBraidedDecomposition
public import CatLib.FusionCategory.MugerDoubleCentralizer
public import CatLib.FusionCategory.MugerIntersection
public import CatLib.FusionCategory.MugerRibbonSplitting

/-! # On the Structure of Modular Categories

Michael Müger (2002). [Source](https://arxiv.org/abs/math/0201017v1)

Take the double centralizer and split off a nondegenerate factor by ribbon equivalence.

[Paper 03 · scope and proofs](../../docs/papers/Modular.md#p03)
-/

open CatLib

-- Theorem 3.2 gives `A″ = A` and `dim(A) * dim(A′) = dim(C)`.
#check ClosedSimpleClasses.doubleCentralizer_of_ambient_nondegenerate
#check ClosedSimpleClasses.categoricalDim_mul_centralizer_spherical
-- Theorem 4.2. The functor restricts to `(X,Y) ↦ X ⊗ Y`.
#check ClosedSimpleClasses.nondegenerate_centralizer_iff
#check ClosedSimpleClasses.mugerBraidedEquivalence
#check ClosedSimpleClasses.mugerBraidedEquivalenceExterior
-- The exterior product of the two twists extends uniquely and is preserved on all objects.
#check DeligneTensorProduct.productEnd
#check DeligneTensorProduct.eq_productEnd_iff
#check ClosedSimpleClasses.multiplication_twist
#check ClosedSimpleClasses.muger_map_productEnd
#check ClosedSimpleClasses.muger_exists_productRibbon
#check ClosedSimpleClasses.mugerRibbonEquivalence
#check ClosedSimpleClasses.mugerRibbonSplitting
