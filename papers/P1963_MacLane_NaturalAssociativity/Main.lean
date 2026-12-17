/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.MonoidalStrictification
public import Mathlib.CategoryTheory.Monoidal.Free.Coherence

/-! # Natural associativity and commutativity

Saunders Mac Lane (1963). [Source](https://www.mscs.dal.ca/~selinger/papers/papers/graphical-bib/public/MacLane-natural-associativity-and-commutativity-1963.pdf#page=6)

Prove coherence of associativity and units and evaluate words to give a monoidal equivalence.

[Paper 39 · scope and proofs](../../docs/papers/Foundations.md#p39)
-/

open CategoryTheory CatLib

-- Coherence for monoidal words and the equivalence obtained by evaluating words.
#check FreeMonoidalCategory.subsingleton_hom
#check Strictification.strictMonoidalEquivalence
#check Strictification.strictMonoidalEquivalence_isMonoidal
