/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Twisting the associator and the unit isomorphisms of a linear monoidal category by scalars,
along a family of natural projections indexed by a group.
-/
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.CategoryTheory.Monoidal.Linear

@[expose] public section
/-! # Twisting an associator along natural projections -/

namespace CatLib.TensorCategory

namespace Twist

open CategoryTheory MonoidalCategory

universe w' w v u

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C]

section

variable [MonoidalLinear k C]

theorem smul_tensorHom {X₁ Y₁ X₂ Y₂ : C} (r : k) (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (r • f) ⊗ₘ g = r • (f ⊗ₘ g) := by
  rw [tensorHom_def, MonoidalLinear.smul_whiskerRight, Linear.smul_comp, ← tensorHom_def]

theorem tensorHom_smul {X₁ Y₁ X₂ Y₂ : C} (r : k) (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    f ⊗ₘ (r • g) = r • (f ⊗ₘ g) := by
  rw [tensorHom_def, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, ← tensorHom_def]

end

variable {G : Type w'} [DecidableEq G]

variable (p : G → ∀ X : C, X ⟶ X) (s : C → Finset G)
  (nat : ∀ (a : G) {X Y : C} (f : X ⟶ Y), p a X ≫ f = f ≫ p a Y)
  (orth : ∀ (a b : G) (X : C), p a X ≫ p b X = if a = b then p a X else 0)
  (total : ∀ X : C, ∑ a ∈ s X, p a X = 𝟙 X)

variable (ω : G → G → G → kˣ)

variable [MonoidalLinear k C] [Group G]
  (tens : ∀ (a b g : G) (X Y : C),
    (p a X ⊗ₘ p b Y) ≫ p g (X ⊗ Y) = if a * b = g then p a X ⊗ₘ p b Y else 0)
  (unit : p 1 (𝟙_ C) = 𝟙 (𝟙_ C))

end Twist

end CatLib.TensorCategory
