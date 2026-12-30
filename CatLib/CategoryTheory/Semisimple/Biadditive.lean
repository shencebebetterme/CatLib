/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.CategoryTheory.Products.Basic

@[expose] public section
/-! # Biadditive functors on pairs of preadditive categories -/

namespace CategoryTheory.Semisimple

open CategoryTheory.Prod

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Preadditive C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Preadditive C₂]
  {E : Type u₃} [Category.{v₃} E] [Preadditive E]

/-- A functor of two variables is biadditive when it is additive on morphisms in each variable
separately. -/
structure IsBiadditive (P : C₁ × C₂ ⥤ E) : Prop where
  /-- Additivity in the first variable. -/
  map_add_left {Z₁ Z₁' : C₁} {Z₂ Z₂' : C₂} (f f' : Z₁ ⟶ Z₁') (g : Z₂ ⟶ Z₂') :
    P.map ((f + f') ×ₘ g) = P.map (f ×ₘ g) + P.map (f' ×ₘ g)
  /-- Additivity in the second variable. -/
  map_add_right {Z₁ Z₁' : C₁} {Z₂ Z₂' : C₂} (f : Z₁ ⟶ Z₁') (g g' : Z₂ ⟶ Z₂') :
    P.map (f ×ₘ (g + g')) = P.map (f ×ₘ g) + P.map (f ×ₘ g')

namespace IsBiadditive

variable {P : C₁ × C₂ ⥤ E}

variable {X X' : C₁} {Y Y' : C₂} (h : IsBiadditive P)
include h

theorem map_zero_left (g : Y ⟶ Y') : P.map ((0 : X ⟶ X') ×ₘ g) = 0 :=
  map_zero (AddMonoidHom.mk' (fun f : X ⟶ X' => P.map (f ×ₘ g)) fun _ _ => h.map_add_left _ _ _)

theorem map_zero_right (f : X ⟶ X') : P.map (f ×ₘ (0 : Y ⟶ Y')) = 0 :=
  map_zero (AddMonoidHom.mk' (fun g : Y ⟶ Y' => P.map (f ×ₘ g)) fun _ _ => h.map_add_right _ _ _)

theorem map_sum_left {α : Type*} (s : Finset α) (f : α → (X ⟶ X')) (g : Y ⟶ Y') :
    P.map ((∑ a ∈ s, f a) ×ₘ g) = ∑ a ∈ s, P.map (f a ×ₘ g) :=
  map_sum (AddMonoidHom.mk' (fun x : X ⟶ X' => P.map (x ×ₘ g))
    fun _ _ => h.map_add_left _ _ _) f s

theorem map_sum_right {β : Type*} (s : Finset β) (f : X ⟶ X') (g : β → (Y ⟶ Y')) :
    P.map (f ×ₘ (∑ b ∈ s, g b)) = ∑ b ∈ s, P.map (f ×ₘ g b) :=
  map_sum (AddMonoidHom.mk' (fun y : Y ⟶ Y' => P.map (f ×ₘ y))
    fun _ _ => h.map_add_right _ _ _) g s

/-- A biadditive functor sends sums in both variables to a double sum. -/
theorem map_sum_sum {α β : Type*} (s : Finset α) (t : Finset β)
    (f : α → (X ⟶ X')) (g : β → (Y ⟶ Y')) :
    P.map ((∑ a ∈ s, f a) ×ₘ (∑ b ∈ t, g b)) = ∑ a ∈ s, ∑ b ∈ t, P.map (f a ×ₘ g b) := by
  simp only [h.map_sum_left, h.map_sum_right]

end IsBiadditive
end CategoryTheory.Semisimple
