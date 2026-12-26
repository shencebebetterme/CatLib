/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
public import Canon.Lemmas.Center.Mate
public import Mathlib.CategoryTheory.Preadditive.HomOrthogonal

@[expose] public section
/-! # Mates are bijective; duals of Hom-orthogonal families -/

open CategoryTheory MonoidalCategory

universe v u

namespace Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section

variable (X X' Y Y' : C) [ExactPairing X X'] [ExactPairing Y Y']

/-- Taking the mate with respect to `(X, X')`, `(Y, Y')` and then the mate back, with the same
two pairings read as pairings of `X'` and `Y'` with their left duals, gives the morphism back. -/
theorem leftMate_rightMate (f : X ⟶ Y) : leftMate Y' Y X' X (rightMate X X' Y Y' f) = f := by
  calc
    _ = 𝟙 _ ⊗≫ η_ Y Y' ▷ X ⊗≫ Y ◁ (rightMate X X' Y Y' f ▷ X ≫ ε_ X X') ⊗≫ 𝟙 _ := by
      dsimp only [leftMate]
      monoidal
    _ = 𝟙 _ ⊗≫ (η_ Y Y' ▷ X ≫ (Y ⊗ Y') ◁ f) ⊗≫ Y ◁ ε_ Y Y' ⊗≫ 𝟙 _ := by
      rw [rightMate_evaluation]
      monoidal
    _ = f ⊗≫ (η_ Y Y' ▷ Y ⊗≫ Y ◁ ε_ Y Y') ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      monoidal
    _ = _ := by
      rw [ExactPairing.evaluation_coevaluation'']
      monoidal

/-- Taking the mate of `g : Y' ⟶ X'` back to `X ⟶ Y` and then the mate again gives `g`. -/
theorem rightMate_leftMate (g : Y' ⟶ X') : rightMate X X' Y Y' (leftMate Y' Y X' X g) = g := by
  calc
    _ = 𝟙 _ ⊗≫ Y' ◁ (η_ X X' ≫ leftMate Y' Y X' X g ▷ X') ⊗≫ ε_ Y Y' ▷ X' ⊗≫ 𝟙 _ := by
      dsimp only [rightMate]
      monoidal
    _ = 𝟙 _ ⊗≫ Y' ◁ η_ Y Y' ⊗≫ ((Y' ⊗ Y) ◁ g ≫ ε_ Y Y' ▷ X') ⊗≫ 𝟙 _ := by
      rw [coevaluation_leftMate]
      monoidal
    _ = 𝟙 _ ⊗≫ (Y' ◁ η_ Y Y' ⊗≫ ε_ Y Y' ▷ Y') ⊗≫ g := by
      rw [whisker_exchange]
      monoidal
    _ = _ := by
      rw [ExactPairing.coevaluation_evaluation'']
      monoidal

/-- The mate construction as a bijection between `X ⟶ Y` and `Y' ⟶ X'`. -/
def rightMateEquiv : (X ⟶ Y) ≃ (Y' ⟶ X') where
  toFun := rightMate X X' Y Y'
  invFun := leftMate Y' Y X' X
  left_inv := leftMate_rightMate X X' Y Y'
  right_inv := rightMate_leftMate X X' Y Y'

end

section preadditive

variable [Preadditive C] [MonoidalPreadditive C] (X X' : C) [ExactPairing X X']

end preadditive

end Pivotal
