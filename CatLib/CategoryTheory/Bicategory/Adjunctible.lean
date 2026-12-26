/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The adjunctible part of a bicategory.
-/
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

@[expose] public section
/-! # The adjunctible part of a bicategory -/

universe w v u

namespace CategoryTheory.Bicategory

open Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- The 1-cell `f` of a bicategory *has all adjoints*: there is a class `P` of 1-cells which
contains `f` and in which every 1-cell has a left adjoint in `P` and a right adjoint in `P`.
The 1-cells with all adjoints form the largest class of 1-cells with this property. -/
def HasAllAdjoints {a b : B} (f : a ⟶ b) : Prop :=
  ∃ P : ∀ ⦃x y : B⦄, (x ⟶ y) → Prop,
    (∀ ⦃x y : B⦄ (g : x ⟶ y), P g →
      (∃ l : y ⟶ x, P l ∧ Nonempty (l ⊣ g)) ∧ ∃ r : y ⟶ x, P r ∧ Nonempty (g ⊣ r)) ∧
    P f

end CategoryTheory.Bicategory
