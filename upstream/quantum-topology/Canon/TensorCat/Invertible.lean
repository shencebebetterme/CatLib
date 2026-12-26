/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Invertible objects of a monoidal category and pointed categories.
-/
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Simple

@[expose] public section
/-! # Invertible objects and pointed categories -/

namespace TensorCat

open CategoryTheory MonoidalCategory

universe v u

/-- An object `X` of a monoidal category is invertible when it has a right dual `Y`, given by
an exact pairing of `X` with `Y`, whose evaluation `Y ⊗ X ⟶ 𝟙_ C` and coevaluation
`𝟙_ C ⟶ X ⊗ Y` are both isomorphisms.

Convention: the dual is Mathlib's right dual (evaluation on `Y ⊗ X`, coevaluation into `X ⊗ Y`); it is required to exist for `X` alone, so the category need not be rigid.

See more: egno-tensor-categories p.60 -/
def IsInvertible {C : Type u} [Category.{v} C] [MonoidalCategory C] (X : C) : Prop :=
  ∃ (Y : C) (_ : ExactPairing X Y), IsIso (ε_ X Y) ∧ IsIso (η_ X Y)

end TensorCat
