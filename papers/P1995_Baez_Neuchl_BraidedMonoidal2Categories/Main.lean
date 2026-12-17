/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.TwoCategory.Center.Ambient
public import CatLib.TwoCategory.Center.Braiding
public import CatLib.TwoCategory.Center.Crossing
public import CatLib.TwoCategory.Center.Hexagon
public import CatLib.TwoCategory.Center.Monodromy
public import CatLib.TwoCategory.Center.Realization
public import CatLib.TwoCategory.Gray.Braided.Half

/-! # Higher-Dimensional Algebra I: Braided Monoidal 2-Categories

John C. Baez and Martin Neuchl (1995). [Source](https://arxiv.org/abs/q-alg/9511013)

Lift a Gray braiding to half-braidings and classify normalized scalar center objects and their hom categories.

[Paper 94 · scope and proofs](../../docs/papers/HigherCenters.md#p94)
-/

open CategoryTheory CatLib CatLib.TwoCategory

#check HigherCenter.Point.scalars
#check HigherCenter.halfBraiding
#check HigherCenter.halfHexagon_pentagon
#check HigherCenter.ambientEquiv
#check HigherCenter.centerClassification
#check HigherCenter.Normalized.homEquivalence
#check HigherCenter.centralSquare_compare
#check HigherCenter.centralSquare_modification
#check HigherCenter.commutator_invariant
#check HigherCenter.crossing
#check HigherCenter.hexagons
#check HigherCenter.coherent
#check HigherCenter.braiding
#check HigherCenter.normalized
#check HigherCenter.transparent_iff
#check HigherCenter.no_syllepsis
#check Gray.Braiding.half
#check Gray.Braiding.half_normalized
#check Gray.Braiding.centralFullyFaithful
