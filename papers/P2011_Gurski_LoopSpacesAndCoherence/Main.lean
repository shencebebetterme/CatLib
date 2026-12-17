/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.TwoCategory.Gray.Braided.Basic
public import CatLib.TwoCategory.Gray.Braided.Coherence
public import CatLib.TwoCategory.Gray.Braided.Compare
public import CatLib.TwoCategory.Gray.Braided.Crossing
public import CatLib.TwoCategory.Gray.Braided.MateHexagon
public import CatLib.TwoCategory.Gray.Braided.Mates
public import CatLib.TwoCategory.Gray.Braided.Ordered
public import CatLib.TwoCategory.Gray.Braided.Reverse

/-! # Loop spaces, and coherence for monoidal and braided monoidal bicategories

Nick Gurski (2011). [Source](https://arxiv.org/abs/1102.0981)

Compare Yang–Baxter pastings and prove uniqueness of the inverse modification compatible with chosen cancellations.

[Paper 95 · scope and proofs](../../docs/papers/HigherCenters.md#p95)
-/

open CategoryTheory CatLib CatLib.TwoCategory

#check Gray.CrossingEquivalence.component
#check Gray.Crossing.Hexagons.splitFirst
#check Gray.Crossing.Hexagons.mixedExchange
#check Gray.Braiding.yangBaxter_eq
#check Gray.Crossing.mate_slide
#check Gray.CrossingEquivalence.existsUnique_comparison
#check Gray.Braiding.mateR_natural
#check Gray.Braiding.mateS_natural
#check Gray.Braiding.reverse_reverse
#check Gray.Ordered.braiding_iff
