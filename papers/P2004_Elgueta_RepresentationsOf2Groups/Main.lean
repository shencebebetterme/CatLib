/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.TwoCategory.Pointed.Rep.Actions
public import CatLib.TwoCategory.Pointed.Rep.Basic
public import CatLib.TwoCategory.Pointed.Rep.Comparison
public import CatLib.TwoCategory.Pointed.Rep.Delooping
public import CatLib.TwoCategory.Pointed.Rep.Induction
public import CatLib.TwoCategory.Pointed.Rep.Pseudonatural
public import CatLib.TwoCategory.Pointed.Rep.Recover

/-! # Representation theory of 2-groups on finite dimensional 2-vector spaces

Josep Elgueta (2004). [Source](https://arxiv.org/abs/math/0408120)

Compare module categories with weak actions on homogeneous lines, intertwiners and modifications.

[Paper 102 · scope and proofs](../../docs/papers/PointedHigher.md#p102)
-/

open CategoryTheory CatLib CatLib.TwoCategory

#check Pointed.WeakAction
#check Pointed.GroupAction
#check Pointed.TwoGroupAction
#check Pointed.scalarAction
#check Pointed.scalar_equivalent_iff
#check Pointed.groupAction
#check Pointed.group_equivalent_iff
#check Pointed.lineCoefficient
#check Pointed.group_onHom
#check Pointed.scalar_onHom
#check Pointed.WeakAction.actEquivalence
#check Pointed.WeakAction.actMul
#check Pointed.WeakAction.intertwine
#check Pointed.WeakAction.modification
#check Pointed.WeakAction.comparison
#check Pointed.WeakAction.deloop
#check Pointed.WeakAction.strong
#check Pointed.WeakAction.onIntertwiners
#check Pointed.WeakAction.recover
#check Pointed.WeakAction.strongRecover
#check Pointed.Rep.simple_iff
#check Pointed.Rep.induce
#check Pointed.Rep.simple_induce
#check Pointed.Rep.stabilizer
#check Pointed.Rep.cosets
#check Pointed.Rep.exists_induction
#check Pointed.Rep.exists_induced_of_simple
#check Pointed.Rep.intertwiners
