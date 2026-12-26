/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.CategoryTheory.Bicategory.Monoidal.Defs.MonoidalBicategory

@[expose] public section
/-! # The unit laws of a monoidal bicategory, by instance search -/

universe w v u

open CategoryTheory Bicategory

namespace Supplements

/-- The proposition `p`, which is about `x`, holds. This is Mathlib's `Fact`, except that instance
search looks for `x` and compares `p` afterwards.

See more: Mathlib, `Fact` -/
class FactAbout {α : Sort*} (x : α) (p : outParam Prop) : Prop where
  /-- The proposition holds. -/
  out : p

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M} {U : TensorUnit S}

/-- The 2-unitors `ν'` have the middle part of `ν` and satisfy the unit laws (SM2.i) and (SM2.ii) of
a monoidal bicategory with the pentagonator `π`. -/
abbrev MonoidalUnitLaws (ν ν' : TwoUnitors U) (π : Pentagonator S) : Prop :=
  FactAbout (ν, π) (ν'.middleApp = ν.middleApp ∧ ν'.UnitPrism₂ π ∧ ν'.UnitPrism₃ π)

end Supplements
