/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Direct sums of 1-morphisms and composition, in a bicategory with additive whiskering.
-/
public import Mathlib.CategoryTheory.Bicategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Preadditive.Biproducts

@[expose] public section
/-! # Direct sums of 1-morphisms and composition -/

namespace CategoryTheory

open Limits

universe w v u v' u'

namespace Bicategory

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]

section Left

variable (hl : ∀ {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} (η θ : g ⟶ h),
  f ◁ (η + θ) = f ◁ η + f ◁ θ)

include hl

/-- If whiskering on the left is additive, it carries the zero 2-morphism to zero. -/
theorem whiskerLeft_zero_of_add {a b c : B} (f : a ⟶ b) (g h : b ⟶ c) :
    f ◁ (0 : g ⟶ h) = 0 := by
  have := hl f (0 : g ⟶ h) 0
  rwa [add_zero, left_eq_add] at this

/-- If whiskering on the left is additive, a composite `f ≫ g` with `g` a zero 1-morphism is a
zero 1-morphism. -/
theorem isZero_comp_right_of_add {a b c : B} (f : a ⟶ b) {g : b ⟶ c} (hg : IsZero g) :
    IsZero (f ≫ g) := by
  rw [IsZero.iff_id_eq_zero, ← whiskerLeft_id, (IsZero.iff_id_eq_zero g).1 hg,
    whiskerLeft_zero_of_add hl]

end Left

end Bicategory

end CategoryTheory
