/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import CatLib.TwoCategory.Gray.DualPair

@[expose] public section
universe w v u₁

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod

namespace CategoryTheory.Bicategory.MonoidalBicategory

variable {B : Type u₁} [Bicategory.{w, v} B] (M : MonoidalBicategory B)

variable {M}

variable (Sm : SymmetricMonoidalBicategory M.toTensorAssociator M.pentagonator M.associahedron
  M.tensorUnit M.twoUnitors)

variable {Sm}

/-- Two squares `u₀ ≫ y₁ ≅ x₁ ≫ u₁`, `u₁ ≫ y₂ ≅ x₂ ≫ u₂` pasted side by side.
Catalogue: qt-def-bicategory-of-coherent-fully-dual-pairs-in-m. -/
def FullyDualPair.sqPaste2 {a₀ a₁ a₂ b₀ b₁ b₂ : B} {u₀ : a₀ ⟶ b₀} {u₁ : a₁ ⟶ b₁}
    {u₂ : a₂ ⟶ b₂} {x₁ : a₀ ⟶ a₁} {x₂ : a₁ ⟶ a₂} {y₁ : b₀ ⟶ b₁} {y₂ : b₁ ⟶ b₂}
    (σ₁ : u₀ ≫ y₁ ≅ x₁ ≫ u₁) (σ₂ : u₁ ≫ y₂ ≅ x₂ ≫ u₂) : u₀ ≫ y₁ ≫ y₂ ≅ (x₁ ≫ x₂) ≫ u₂ :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso σ₁ y₂ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso x₁ σ₂ ≪≫ (α_ _ _ _).symm

end CategoryTheory.Bicategory.MonoidalBicategory
