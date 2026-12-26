/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Additivity and linearity of traces and partial traces; traces over decompositions.
-/
public import CatLib.TensorCategory.Pivotal.IteratedTrace
public import Mathlib.CategoryTheory.Monoidal.Linear

@[expose] public section
/-! # Traces in preadditive and linear monoidal categories -/

open CategoryTheory MonoidalCategory

universe v u

namespace Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C]

section additive

variable (X X' : C) [ExactPairing X X'] [ExactPairing X' X]

/-- The right trace is additive. -/
theorem rightTrace_add (f g : X ⟶ X) :
    rightTrace X X' (f + g) = rightTrace X X' f + rightTrace X X' g := by
  simp [rightTrace]

/-- The right trace of zero is zero. -/
theorem rightTrace_zero : rightTrace X X' (0 : X ⟶ X) = 0 := by
  simp [rightTrace]

/-- The right trace commutes with finite sums. -/
theorem rightTrace_sum {J : Type*} (s : Finset J) (f : J → (X ⟶ X)) :
    rightTrace X X' (∑ j ∈ s, f j) = ∑ j ∈ s, rightTrace X X' (f j) := by
  simp [rightTrace, sum_whiskerRight, Preadditive.comp_sum,
    Preadditive.sum_comp]

/-- The left trace commutes with finite sums. -/
theorem leftTrace_sum {J : Type*} (s : Finset J) (f : J → (X ⟶ X)) :
    leftTrace X X' (∑ j ∈ s, f j) = ∑ j ∈ s, leftTrace X X' (f j) := by
  simp [leftTrace, whiskerLeft_sum, Preadditive.comp_sum,
    Preadditive.sum_comp]

/-- The right partial trace commutes with finite sums. -/
theorem rightPartialTrace_sum {V W : C} {J : Type*} (s : Finset J) (h : J → (V ⊗ X ⟶ W ⊗ X)) :
    rightPartialTrace X X' (∑ j ∈ s, h j) = ∑ j ∈ s, rightPartialTrace X X' (h j) := by
  simp [rightPartialTrace, sum_whiskerRight, Preadditive.comp_sum,
    Preadditive.sum_comp]

/-- The left partial trace commutes with finite sums. -/
theorem leftPartialTrace_sum {V W : C} {J : Type*} (s : Finset J) (h : J → (X ⊗ V ⟶ X ⊗ W)) :
    leftPartialTrace X X' (∑ j ∈ s, h j) = ∑ j ∈ s, leftPartialTrace X X' (h j) := by
  simp [leftPartialTrace, whiskerLeft_sum, Preadditive.comp_sum,
    Preadditive.sum_comp]

end additive

section linear

variable {k : Type*} [Semiring k] [Linear k C] [MonoidalLinear k C]

variable (X X' : C) [ExactPairing X X'] [ExactPairing X' X]

/-- The right trace is `k`-linear. -/
theorem rightTrace_smul (a : k) (f : X ⟶ X) :
    rightTrace X X' (a • f) = a • rightTrace X X' f := by
  simp [rightTrace]

/-- The left trace is `k`-linear. -/
theorem leftTrace_smul (a : k) (f : X ⟶ X) :
    leftTrace X X' (a • f) = a • leftTrace X X' f := by
  simp [leftTrace]

/-- The right partial trace is `k`-linear. -/
theorem rightPartialTrace_smul {V W : C} (a : k) (h : V ⊗ X ⟶ W ⊗ X) :
    rightPartialTrace X X' (a • h) = a • rightPartialTrace X X' h := by
  simp [rightPartialTrace]

end linear

section decomposition

variable (X X' : C) [ExactPairing X X'] [ExactPairing X' X]
variable {J : Type*} (s : Finset J) (Z Z' : J → C) [∀ j, ExactPairing (Z j) (Z' j)]
  [∀ j, ExactPairing (Z' j) (Z j)]

end decomposition

end Pivotal
