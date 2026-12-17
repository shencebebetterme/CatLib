/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.TwoCategory.Gray.Algebra.Basic
public import CatLib.TwoCategory.Gray.Algebra.Identity
public import CatLib.TwoCategory.Gray.Algebra.Morphism
public import CatLib.TwoCategory.Gray.Algebra.Ordered
public import CatLib.TwoCategory.Morita.BimoduleAdjoint
public import CatLib.TwoCategory.Morita.OrbitSplit
public import CatLib.TwoCategory.TwoVect.Algebra.Classification
public import CatLib.TwoCategory.TwoVect.Algebra.Morphisms
public import CatLib.TwoCategory.TwoVect.Algebra.Rigid
public import CatLib.TwoCategory.TwoVect.BraidedAlgebra.Basic
public import CatLib.TwoCategory.TwoVect.BraidedAlgebra.Opposite
public import CatLib.TwoCategory.TwoVect.ConnectedAlgebra.Basic
public import CatLib.TwoCategory.TwoVect.ConnectedAlgebra.Identification
public import CatLib.TwoCategory.TwoVect.ConnectedAlgebra.Separable

/-! # Rigid and Separable Algebras in Fusion 2-Categories

Thibault D. Décoppet (2022). [Source](https://arxiv.org/abs/2205.06453)

Identify algebras in 2Vect with linear monoidal presentations and split multiplication for multifusion input in characteristic zero.

[Paper 92 · scope and proofs](../../docs/papers/HigherAlgebra.md#p92)
-/

open CategoryTheory CatLib CatLib.TwoCategory

#check Gray.Algebra.regular
#check Gray.Algebra.id
#check Gray.Algebra.Hom.regular
#check Gray.Ordered.freeAdjunction
#check TwoVect.algebraClassEquiv
#check TwoVect.AlgebraObject.Map.homEquivalence
#check TwoVect.rigidAlgebraClassEquiv
#check TwoVect.connectedRigidAlgebraClassEquiv
#check TwoVect.AlgebraObject.doubleOpposite
#check TwoVect.AlgebraObject.braidingEquiv
#check BimoduleFunctor.adjoint
#check BimoduleFunctor.adjoint_left_triangle
#check BimoduleFunctor.adjoint_right_triangle
#check TwoVect.AlgebraObject.separable_of_bimodule_product
#check ModCat.separableOfDominant
#check TwoVect.Enveloping.ofMultifusionIso
#check TwoVect.AlgebraObject.envelopingIso
#check TwoVect.AlgebraObject.separableMultiplication
