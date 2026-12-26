/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

@[expose] public section
/-! # Braid group representations on tensor powers -/

namespace BraidRep

open CategoryTheory MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The `n`-th tensor power `X^{⊗n}` of an object `X` of a monoidal category: `X^{⊗0}` is the
unit object and `X^{⊗(n+1)} = X ⊗ X^{⊗n}`.

See more: standard textbooks
Convention: the power is bracketed to the right and ends in the unit, `X ⊗ (X ⊗ (⋯ ⊗ (X ⊗ 𝟙)))`; other bracketings are canonically isomorphic to it. -/
def tensorPow (X : C) : ℕ → C
  | 0 => 𝟙_ C
  | n + 1 => X ⊗ tensorPow X n

variable [BraidedCategory C]

end BraidRep
