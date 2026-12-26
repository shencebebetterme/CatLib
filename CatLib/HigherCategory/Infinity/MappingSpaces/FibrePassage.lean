/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.HigherCategory.Infinity.Cofinal
public import CatLib.HigherCategory.SimplicialSet.KanHomotopy

@[expose] public section
/-! # From homotopies over a base to homotopy equivalences of fibres -/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits

namespace InfinityCat

variable {S P A B A₀ B₀ : SSet.{u}} {a : P ⟶ S}

/-- A simplicial homotopy given by its cylinder and the values at the two ends. -/
noncomputable def homotopyOfCylinder {X Y : SSet.{u}} {f g : X ⟶ Y} (k : X ⊗ Δ[1] ⟶ Y)
    (h₀ : ι₀ ≫ k = f) (h₁ : ι₁ ≫ k = g) : Homotopy f g where
  h := k
  h₀ := h₀
  h₁ := h₁
  rel := by
    ext n ⟨⟨x, hx⟩, _⟩
    exact hx.elim

end InfinityCat
