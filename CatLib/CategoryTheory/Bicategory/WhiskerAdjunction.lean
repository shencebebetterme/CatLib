/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Composition with an adjoint 1-morphism of a bicategory is an adjoint functor.
-/
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

@[expose] public section
/-! # Composing with a pair of adjoint 1-morphisms -/

universe w v u

namespace CategoryTheory.Bicategory.Adjunction

open Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {x y : B} {f : x ⟶ y} {g : y ⟶ x}

/-- Composing on the right with a left adjoint `f` is left adjoint to composing on the right
with its right adjoint `g`.  The unit at `h` is `h ⟶ h ≫ 𝟙 ⟶ h ≫ f ≫ g`, and the counit at `k`
is `k ≫ g ≫ f ⟶ k ≫ 𝟙 ⟶ k`. -/
def postcompAdj (adj : f ⊣ g) (z : B) : postcomp z f ⊣ postcomp z g where
  unit :=
    { app := fun h => (ρ_ h).inv ≫ h ◁ adj.unit ≫ (α_ h f g).inv
      naturality := fun h h' φ => by
        change φ ≫ _ = _ ≫ (φ ▷ f) ▷ g
        calc _ = 𝟙 _ ⊗≫ (φ ▷ 𝟙 x ≫ h' ◁ adj.unit) ⊗≫ 𝟙 _ := by bicategory
          _ = 𝟙 _ ⊗≫ (h ◁ adj.unit ≫ φ ▷ (f ≫ g)) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
          _ = _ := by bicategory }
  counit :=
    { app := fun k => (α_ k g f).hom ≫ k ◁ adj.counit ≫ (ρ_ k).hom
      naturality := fun k k' φ => by
        change (φ ▷ g) ▷ f ≫ _ = _ ≫ φ
        calc _ = 𝟙 _ ⊗≫ (φ ▷ (g ≫ f) ≫ k' ◁ adj.counit) ⊗≫ 𝟙 _ := by bicategory
          _ = 𝟙 _ ⊗≫ (k ◁ adj.counit ≫ φ ▷ 𝟙 y) ⊗≫ 𝟙 _ := by rw [whisker_exchange]
          _ = _ := by bicategory }
  left_triangle_components := fun h => by
    change ((ρ_ h).inv ≫ h ◁ adj.unit ≫ (α_ h f g).inv) ▷ f ≫
      (α_ (h ≫ f) g f).hom ≫ (h ≫ f) ◁ adj.counit ≫ (ρ_ (h ≫ f)).hom = 𝟙 (h ≫ f)
    calc _ = 𝟙 _ ⊗≫ h ◁ leftZigzag adj.unit adj.counit ⊗≫ 𝟙 _ := by
          simp only [leftZigzag]; bicategory
      _ = _ := by rw [adj.left_triangle]; bicategory
  right_triangle_components := fun k => by
    change ((ρ_ (k ≫ g)).inv ≫ (k ≫ g) ◁ adj.unit ≫ (α_ (k ≫ g) f g).inv) ≫
      ((α_ k g f).hom ≫ k ◁ adj.counit ≫ (ρ_ k).hom) ▷ g = 𝟙 (k ≫ g)
    calc _ = 𝟙 _ ⊗≫ k ◁ rightZigzag adj.unit adj.counit ⊗≫ 𝟙 _ := by
          simp only [rightZigzag]; bicategory
      _ = _ := by rw [adj.right_triangle]; bicategory

end CategoryTheory.Bicategory.Adjunction

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B] {x y : B}

end CategoryTheory.Bicategory
