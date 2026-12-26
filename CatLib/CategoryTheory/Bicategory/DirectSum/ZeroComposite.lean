/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Zero composites of the inclusions and projections of a direct sum of objects of a bicategory.
-/
public import Mathlib.CategoryTheory.Bicategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryBiproducts
public import Mathlib.CategoryTheory.Preadditive.Basic

@[expose] public section
/-! # Zero composites in a direct sum of objects -/

namespace CategoryTheory.Bicategory

open Limits

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]

/-- If two 1-endomorphisms `f` and `g` of an object are retracts of its identity 1-morphism, by
`j : f ⟶ 𝟙` with retraction `q` and `j' : g ⟶ 𝟙` with retraction `q'`, and the composite
`j ≫ q' : f ⟶ g` is zero, then `f ≫ g` is a zero 1-morphism. -/
theorem isZero_comp_of_retract_id {a : B} {f g : a ⟶ a} (j : f ⟶ 𝟙 a) (q : 𝟙 a ⟶ f)
    (j' : g ⟶ 𝟙 a) (q' : 𝟙 a ⟶ g) (hf : j ≫ q = 𝟙 f) (hg : j' ≫ q' = 𝟙 g) (h : j ≫ q' = 0) :
    IsZero (f ≫ g) := by
  rw [IsZero.iff_id_eq_zero]
  have h1 : 𝟙 (f ≫ g) = f ◁ j' ≫ f ◁ q' := by rw [← whiskerLeft_comp, hg, whiskerLeft_id]
  have h2 : 𝟙 (f ≫ g) = j ▷ g ≫ q ▷ g := by rw [← comp_whiskerRight, hf, id_whiskerRight]
  have key : f ◁ q' ≫ j ▷ g = 0 := by
    rw [whisker_exchange, whiskerRight_id, id_whiskerLeft]
    simp only [Category.assoc]
    rw [unitors_equal, Iso.inv_hom_id_assoc, reassoc_of% h, zero_comp, comp_zero]
  calc 𝟙 (f ≫ g) = 𝟙 (f ≫ g) ≫ 𝟙 (f ≫ g) := (Category.id_comp _).symm
    _ = (f ◁ j' ≫ f ◁ q') ≫ j ▷ g ≫ q ▷ g := by rw [← h1, ← h2]
    _ = 0 := by rw [Category.assoc, reassoc_of% key, zero_comp, comp_zero]

variable {X₁ X₂ P : B} {ι₁ : X₁ ⟶ P} {π₁ : P ⟶ X₁} {ι₂ : X₂ ⟶ P} {π₂ : P ⟶ X₂}

end CategoryTheory.Bicategory
