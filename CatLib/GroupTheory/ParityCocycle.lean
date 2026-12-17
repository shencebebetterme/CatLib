/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:53:19 +08:00
-/
module

public import CatLib.GroupTheory.AssociatorCocycle
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Group.TypeTags.Finite

/-! # Three-cocycles on the parity grading -/

@[expose] public section

namespace CatLib

variable {A : Type*} [CommGroup A]

/-- The normalized three-cochain on the cyclic group of order two with value `ε`
at the triple of odd degrees. Its value on every other triple is the identity. -/
def parityAssociator (ε : A) (a b c : Multiplicative (ZMod 2)) : A :=
  if a.toAdd = 1 ∧ b.toAdd = 1 ∧ c.toAdd = 1 then ε else 1

/-- A two-torsion coefficient `ε` gives a three-cocycle on the parity grading. -/
theorem parityAssociator_isCocycle (ε : A) (hε : ε * ε = 1) :
    IsAssociatorCocycle (parityAssociator ε) := by
  intro a b c d
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp +decide [parityAssociator, hε]

end CatLib
