/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.TwoCategory.Pointed.Graded.Basic
public import CatLib.TwoCategory.Pointed.Graded.Condensation
public import CatLib.TwoCategory.Pointed.Graded.Convolution
public import CatLib.TwoCategory.Pointed.Graded.Exact
public import CatLib.TwoCategory.Pointed.Graded.Functor
public import CatLib.TwoCategory.Pointed.Graded.Loops
public import CatLib.TwoCategory.Pointed.Graded.Matrix
public import CatLib.TwoCategory.Pointed.Graded.Reindex
public import CatLib.TwoCategory.Pointed.Graded.Rules
public import CatLib.TwoCategory.Pointed.Graded.Simple

/-! # Fusion 2-categories with no line operators are grouplike

Theo Johnson-Freyd and Matthew Yu (2020). [Source](https://arxiv.org/abs/2010.07950)

Compute the simple graded objects, their linear loop categories and both convolution inverses.

[Paper 101 · scope and proofs](../../docs/papers/PointedHigher.md#p101)
-/

open CategoryTheory CatLib CatLib.TwoCategory

#check GradedTwoVect.bicategory
#check GradedTwoVect.eval
#check GradedTwoVect.matrixEquivalence
#check GradedTwoVect.equivalent_iff
#check GradedTwoVect.components
#check GradedTwoVect.simple_iff_delta
#check GradedTwoVect.loopEquivalence
#check GradedTwoVect.isZero_of_ne
#check GradedTwoVect.decomposition
#check GradedTwoVect.finiteSemisimple_iff
#check GradedTwoVect.reindexEquivalence
#check GradedTwoVect.convolution
#check GradedTwoVect.fibreDirectSum
#check GradedTwoVect.rank_convolution
#check GradedTwoVect.convolution_delta
#check GradedTwoVect.simple_inverse
#check GradedTwoVect.simple_iff_invertible
#check GradedTwoVect.convolutionFunctor
#check GradedTwoVect.convolutionIdentity
#check GradedTwoVect.convolutionComposite
#check GradedTwoVect.convolutionBilinear
#check GradedTwoVect.regular_generates
