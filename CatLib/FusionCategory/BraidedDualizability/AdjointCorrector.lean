/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Adjoints of 1-morphisms that intertwine a pair of mutually adjoint ones.
-/
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

@[expose] public section
/-! # The adjoint as a corrector -/

namespace BraidedDualizability.ThreeCells

open CategoryTheory Bicategory Category

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] {a b : B}

/-- A 1-morphism isomorphic to a left adjoint is one, with the same right adjoint. -/
theorem nonempty_adjunction_of_iso_left {f f₀ : a ⟶ b} {g : b ⟶ a} (adj : f₀ ⊣ g) (i : f₀ ≅ f) :
    Nonempty (f ⊣ g) := by
  refine ⟨{ unit := adj.unit ≫ i.hom ▷ g, counit := g ◁ i.inv ≫ adj.counit,
            left_triangle := ?_, right_triangle := ?_ }⟩
  · calc leftZigzag (adj.unit ≫ i.hom ▷ g) (g ◁ i.inv ≫ adj.counit)
        = adj.unit ▷ f ⊗≫ (i.hom ▷ (g ≫ f) ≫ f ◁ (g ◁ i.inv ≫ adj.counit)) := by bicategory
      _ = 𝟙 _ ⊗≫ (adj.unit ▷ f ≫ (f₀ ≫ g) ◁ i.inv) ⊗≫ f₀ ◁ adj.counit ⊗≫ i.hom ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ i.inv ⊗≫ leftZigzag adj.unit adj.counit ⊗≫ i.hom ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ (i.inv ≫ i.hom) ⊗≫ 𝟙 _ := by rw [adj.left_triangle]; bicategory
      _ = (λ_ f).hom ≫ (ρ_ f).inv := by rw [i.inv_hom_id]; bicategory
  · calc rightZigzag (adj.unit ≫ i.hom ▷ g) (g ◁ i.inv ≫ adj.counit)
        = g ◁ adj.unit ⊗≫ g ◁ ((i.hom ≫ i.inv) ▷ g) ⊗≫ adj.counit ▷ g := by bicategory
      _ = rightZigzag adj.unit adj.counit := by rw [i.hom_inv_id]; bicategory
      _ = (ρ_ g).hom ≫ (λ_ g).inv := adj.right_triangle

/-- A 1-morphism isomorphic to a right adjoint is one, with the same left adjoint. -/
theorem nonempty_adjunction_of_iso_right {f : a ⟶ b} {g g₀ : b ⟶ a} (adj : f ⊣ g₀) (i : g₀ ≅ g) :
    Nonempty (f ⊣ g) := by
  refine ⟨{ unit := adj.unit ≫ f ◁ i.hom, counit := i.inv ▷ f ≫ adj.counit,
            left_triangle := ?_, right_triangle := ?_ }⟩
  · calc leftZigzag (adj.unit ≫ f ◁ i.hom) (i.inv ▷ f ≫ adj.counit)
        = adj.unit ▷ f ⊗≫ f ◁ ((i.hom ≫ i.inv) ▷ f) ⊗≫ f ◁ adj.counit := by bicategory
      _ = leftZigzag adj.unit adj.counit := by rw [i.hom_inv_id]; bicategory
      _ = (λ_ f).hom ≫ (ρ_ f).inv := adj.left_triangle
  · calc rightZigzag (adj.unit ≫ f ◁ i.hom) (i.inv ▷ f ≫ adj.counit)
        = g ◁ adj.unit ⊗≫ ((g ≫ f) ◁ i.hom ≫ (i.inv ▷ f ≫ adj.counit) ▷ g) := by bicategory
      _ = 𝟙 _ ⊗≫ (g ◁ adj.unit ≫ i.inv ▷ (f ≫ g₀)) ⊗≫ adj.counit ▷ g₀ ⊗≫ i.hom ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ i.inv ⊗≫ rightZigzag adj.unit adj.counit ⊗≫ i.hom ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]; bicategory
      _ = 𝟙 _ ⊗≫ (i.inv ≫ i.hom) ⊗≫ 𝟙 _ := by rw [adj.right_triangle]; bicategory
      _ = (ρ_ g).hom ≫ (λ_ g).inv := by rw [i.inv_hom_id]; bicategory

section Corrector

variable {u : a ⟶ b} {v : b ⟶ a} {M N : b ⟶ b}

end Corrector

end BraidedDualizability.ThreeCells
