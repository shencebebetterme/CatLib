/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
First-order changes of the constraints of a monoidal category and first-order gauges.
-/
public import CatLib.TensorCategory.Existence

@[expose] public section
/-! # First-order changes of the constraints and first-order gauges -/

namespace CatLib.TensorCategory.Ocneanu

open CategoryTheory MonoidalCategory

universe w v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]

/-- A first-order change of the associativity and unit constraints: families of morphisms,
natural in all variables. -/
@[ext]
structure Change (C : Type u) [Category.{v} C] [MonoidalCategory C] where
  /-- change of the associator -/
  a : ∀ X Y Z : C, (X ⊗ Y) ⊗ Z ⟶ X ⊗ (Y ⊗ Z)
  /-- change of the left unitor -/
  l : ∀ X : C, 𝟙_ C ⊗ X ⟶ X
  /-- change of the right unitor -/
  r : ∀ X : C, X ⊗ 𝟙_ C ⟶ X
  a_naturality : ∀ {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C} (f₁ : X₁ ⟶ Y₁) (f₂ : X₂ ⟶ Y₂) (f₃ : X₃ ⟶ Y₃),
    ((f₁ ⊗ₘ f₂) ⊗ₘ f₃) ≫ a Y₁ Y₂ Y₃ = a X₁ X₂ X₃ ≫ (f₁ ⊗ₘ (f₂ ⊗ₘ f₃))
  l_naturality : ∀ {X Y : C} (f : X ⟶ Y), (𝟙_ C ◁ f) ≫ l Y = l X ≫ f
  r_naturality : ∀ {X Y : C} (f : X ⟶ Y), (f ▷ 𝟙_ C) ≫ r Y = r X ≫ f

/-- A first-order gauge: a natural family of endomorphisms of `X ⊗ Y` and an endomorphism of
the unit object. -/
@[ext]
structure Gauge (C : Type u) [Category.{v} C] [MonoidalCategory C] where
  /-- the family -/
  m : ∀ X Y : C, X ⊗ Y ⟶ X ⊗ Y
  /-- the endomorphism of the unit -/
  e : 𝟙_ C ⟶ 𝟙_ C
  m_naturality : ∀ {X₁ X₂ Y₁ Y₂ : C} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂),
    (f ⊗ₘ g) ≫ m Y₁ Y₂ = m X₁ X₂ ≫ (f ⊗ₘ g)

end CatLib.TensorCategory.Ocneanu
