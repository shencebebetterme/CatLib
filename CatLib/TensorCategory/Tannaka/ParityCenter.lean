/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.TensorCategory.Tannaka.Parity
public import Mathlib.CategoryTheory.Monoidal.Center
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-! # A parity gives a half-braiding on the tensor unit -/

@[expose] public section
namespace CatLib.Parity
open CategoryTheory MonoidalCategory
variable {C : Type*} [Category* C] [MonoidalCategory C] (p : Parity C)

/-- Parity is its own inverse. -/
def iso (X : C) : X ≅ X where
  hom := p.app X
  inv := p.app X
  hom_inv_id := p.square X
  inv_hom_id := p.square X

/-- Move the unit through an object by applying parity between the two unitors. -/
def halfBraiding : HalfBraiding (𝟙_ C) where
  β U := λ_ U ≪≫ p.iso U ≪≫ (ρ_ U).symm
  monoidal U U' := by
    change (λ_ (U ⊗ U')).hom ≫ p.app (U ⊗ U') ≫ (ρ_ (U ⊗ U')).inv =
      (α_ _ _ _).inv ≫ ((λ_ U).hom ≫ p.app U ≫ (ρ_ U).inv) ▷ U' ≫ (α_ _ _ _).hom ≫
        U ◁ ((λ_ U').hom ≫ p.app U' ≫ (ρ_ U').inv) ≫ (α_ _ _ _).inv
    rw [p.tensor, MonoidalCategory.tensorHom_def]
    monoidal
  naturality {U U'} f := by
    change 𝟙_ C ◁ f ≫ (λ_ U').hom ≫ p.app U' ≫ (ρ_ U').inv =
      ((λ_ U).hom ≫ p.app U ≫ (ρ_ U).inv) ≫ f ▷ 𝟙_ C
    rw [leftUnitor_naturality_assoc, reassoc_of% (p.natural f), Category.assoc,
      Category.assoc, rightUnitor_inv_naturality]

end CatLib.Parity
