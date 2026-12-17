/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.TwoCategory.Structural.Rigidity.Conjugacy
public import CatLib.TwoCategory.Structural.Rigidity.Extension
public import CatLib.TwoCategory.Structural.Rigidity.Graded
public import CatLib.TwoCategory.Structural.Rigidity.Marked
public import CatLib.TwoCategory.Structural.Rigidity.Restriction
public import CatLib.TwoCategory.Structural.Rigidity.Specialization
public import CatLib.TwoCategory.Structural.Rigidity.Wreath
public import CatLib.TwoCategory.Structural.Symmetry

/-! # Extension Theory and Fermionic Strongly Fusion 2-Categories

Thibault Didier Décoppet (2024). [Source](https://arxiv.org/abs/2403.03211)

Classify scalar extensions of a fixed group sequence and compute the obstruction for a split extension of order 32.

[Paper 107 · scope and proofs](../../docs/papers/Structural.md#p107)
-/

open CategoryTheory CatLib CatLib.TwoCategory

#check Structural.Rigidity.Sequence.component
#check Structural.Rigidity.Sequence.embed_local
#check Structural.Rigidity.Sequence.orthogonal
#check Structural.Rigidity.Sequence.factor
#check Structural.Rigidity.Sequence.rank
#check Structural.Rigidity.restriction_apply
#check Structural.Rigidity.obstruction_zero_iff
#check Structural.Rigidity.obstruction_retract
#check Structural.Rigidity.strictify
#check Structural.Rigidity.extension_iff
#check Structural.Rigidity.extensionClasses
#check Structural.Rigidity.extensionKernel
#check Structural.Rigidity.finite_extensions
#check Structural.Rigidity.conjugateGauge
#check Structural.Rigidity.obstructed_by_conjugacy
#check Structural.Rigidity.Wreath.sequence
#check Structural.Rigidity.Wreath.order_example
#check Structural.Rigidity.Wreath.klein_no_extension
#check Structural.Rigidity.Marked.finite_marked
#check Structural.Rigidity.Marked.card_marked_le
#check Structural.Rigidity.Marked.obstruction_specializes
#check Structural.Rigidity.Marked.specialize
#check Structural.Rigidity.Marked.formal
#check Structural.Symmetry.ofGauge
#check Structural.Symmetry.mul_gauge
#check Structural.Symmetry.degree
#check Structural.Symmetry.mem_range
#check Structural.Symmetry.kernel
#check Structural.Symmetry.order
#check Structural.Symmetry.finite
