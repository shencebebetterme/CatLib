/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
public import Mathlib.CategoryTheory.Functor.FullyFaithful
public import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

@[expose] public section
/-! # Units with the universal property, and bent counits -/

universe w v u w₁ u₁ w₂ u₂

namespace CategoryTheory.Bicategory.Adjunction

variable {B : Type u} [Bicategory.{w, v} B] {a b : B} {f : a ⟶ b} {g : b ⟶ a} (adj : f ⊣ g)

/-- The unit followed by the 2-morphisms out of the right adjoint gives each 2-morphism
`𝟙 a ⟶ f ≫ k` exactly once. -/
theorem comp_whiskerLeft_unit_bijective (k : b ⟶ a) :
    Function.Bijective fun θ : g ⟶ k => adj.unit ≫ f ◁ θ := by
  have h := ((Iso.homFromEquiv (Z := k) (ρ_ g).symm).trans
    (adj.homEquiv₁ (g := 𝟙 a) (h := k)).symm).bijective
  convert h using 2 with θ
  simp [homEquiv₁_symm_apply, Iso.homFromEquiv]

end CategoryTheory.Bicategory.Adjunction
