/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
The diagonal maps of a contractible simplicial set.
-/
public import Canon.Lemmas.HigherCat.NerveEquivalence
public import Mathlib.CategoryTheory.CodiscreteCategory
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

@[expose] public section
/-! # Diagonal maps of contractible simplicial sets -/

universe w u

open CategoryTheory Simplicial MonoidalCategory Limits Opposite

namespace HigherCat

variable {X : SSet.{u}}

/-- The simplicial homotopy given by a map on the cylinder with prescribed ends. -/
noncomputable def homotopyOfEnds {Y : SSet.{u}} {f g : X ⟶ Y} (h : X ⊗ Δ[1] ⟶ Y)
    (h₀ : SSet.ι₀ ≫ h = f) (h₁ : SSet.ι₁ ≫ h = g) : SSet.Homotopy f g where
  h := h
  h₀ := h₀
  h₁ := h₁
  rel := by
    ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx

end HigherCat
