/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Calculus of mates with respect to arbitrary exact pairings.
-/
public import Canon.Lemmas.Pivotal.Mates
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Monoidal.Preadditive

@[expose] public section
/-! # Calculus of mates -/

open CategoryTheory MonoidalCategory Pivotal

universe v u

namespace CenterInduction

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Basic

variable (X X' Y Y' : C) [ExactPairing X X'] [ExactPairing Y Y']

/-- A morphism `g : Y' ⟶ X'` which slides through the coevaluations like the mate of `f`
is the mate of `f`. -/
theorem eq_rightMate_of_coevaluation (f : X ⟶ Y) (g : Y' ⟶ X')
    (h : η_ Y Y' ≫ Y ◁ g = η_ X X' ≫ f ▷ X') : g = rightMate X X' Y Y' f := by
  have h' := coevaluation_rightMate X X' Y Y' f
  have key : ∀ u : Y' ⟶ X', u = (ρ_ Y').inv ≫ Y' ◁ (η_ Y Y' ≫ Y ◁ u) ≫ (α_ Y' Y X').inv ≫
      ε_ Y Y' ▷ X' ≫ (λ_ X').hom := by
    intro u
    calc u = 𝟙 _ ⊗≫ (Y' ◁ η_ Y Y' ⊗≫ ε_ Y Y' ▷ Y') ⊗≫ u := by
          rw [ExactPairing.coevaluation_evaluation'']; monoidal
      _ = 𝟙 _ ⊗≫ Y' ◁ η_ Y Y' ⊗≫ (ε_ Y Y' ▷ Y' ≫ 𝟙_ C ◁ u) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ Y' ◁ η_ Y Y' ⊗≫ ((Y' ⊗ Y) ◁ u ≫ ε_ Y Y' ▷ X') ⊗≫ 𝟙 _ := by
          rw [whisker_exchange]
      _ = _ := by monoidal
  rw [key g, key (rightMate X X' Y Y' f), h, h']

/-- The mate of an identity, for one and the same pairing, is the identity. -/
theorem rightMate_id : rightMate X X' X X' (𝟙 X) = 𝟙 X' :=
  (eq_rightMate_of_coevaluation X X' X X' (𝟙 X) (𝟙 X') (by simp)).symm

variable {X X' Y Y'}

/-- The mate of a composite is the composite of the mates in the opposite order. -/
theorem rightMate_comp {Z Z' : C} [ExactPairing Z Z'] (f : X ⟶ Y) (g : Y ⟶ Z) :
    rightMate X X' Z Z' (f ≫ g) = rightMate Y Y' Z Z' g ≫ rightMate X X' Y Y' f := by
  symm
  apply eq_rightMate_of_coevaluation
  rw [MonoidalCategory.whiskerLeft_comp, ← Category.assoc, coevaluation_rightMate,
    Category.assoc, ← whisker_exchange, ← Category.assoc, coevaluation_rightMate]
  simp

end Basic

section Additive

variable [Preadditive C] [MonoidalPreadditive C]
variable {X X' Y Y' : C} [ExactPairing X X'] [ExactPairing Y Y']

/-- The mate of a zero morphism is zero. -/
theorem rightMate_zero : rightMate X X' Y Y' (0 : X ⟶ Y) = 0 :=
  (eq_rightMate_of_coevaluation X X' Y Y' 0 0 (by simp)).symm

variable {k : Type*} [Semiring k] [Linear k C] [MonoidalLinear k C]

end Additive

section Tensor

variable {X X' Y Y' : C} [ExactPairing X X'] [ExactPairing Y Y']

variable (X X')

end Tensor

section LeftBasic

variable (X X' Y Y' : C) [ExactPairing X' X] [ExactPairing Y' Y]

variable {X X' Y Y'}

end LeftBasic

section Agree

variable {X X' Y Y' : C} [ExactPairing X X'] [ExactPairing X' X] [ExactPairing Y Y']
  [ExactPairing Y' Y]

end Agree

section Flip

variable (A A' A'' : C) [ExactPairing A A'] [ExactPairing A' A] [ExactPairing A' A'']
  [ExactPairing A'' A']

end Flip

end CenterInduction
