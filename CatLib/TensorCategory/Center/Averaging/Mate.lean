/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module
/-
Calculus of mates with respect to arbitrary exact pairings.
-/
public import CatLib.TensorCategory.Pivotal.Mates
public import CatLib.CategoryTheory.Monoidal.Duality.MateNaturality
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

/-- A morphism `g : Y' ⟶ X'` which slides through the evaluations like the mate of `f`
is the mate of `f`. -/
theorem eq_rightMate_of_evaluation (f : X ⟶ Y) (g : Y' ⟶ X')
    (h : g ▷ X ≫ ε_ X X' = Y' ◁ f ≫ ε_ Y Y') : g = rightMate X X' Y Y' f :=
  (CatLib.exactPairing_mate_of_cap f g h).symm

/-- The mate of an identity, for one and the same pairing, is the identity. -/
theorem rightMate_id : rightMate X X' X X' (𝟙 X) = 𝟙 X' :=
  @rightAdjointMate_id C _ _ X ⟨X'⟩

variable {X X' Y Y'}

/-- The mate of a composite is the composite of the mates in the opposite order. -/
theorem rightMate_comp {Z Z' : C} [ExactPairing Z Z'] (f : X ⟶ Y) (g : Y ⟶ Z) :
    rightMate X X' Z Z' (f ≫ g) = rightMate Y Y' Z Z' g ≫ rightMate X X' Y Y' f :=
  @comp_rightAdjointMate C _ _ X Y Z ⟨X'⟩ ⟨Y'⟩ ⟨Z'⟩ f g

end Basic

section Additive

variable [Preadditive C] [MonoidalPreadditive C]
variable {X X' Y Y' : C} [ExactPairing X X'] [ExactPairing Y Y']

/-- The mate of a zero morphism is zero. -/
theorem rightMate_zero : rightMate X X' Y Y' (0 : X ⟶ Y) = 0 :=
  (eq_rightMate_of_coevaluation X X' Y Y' 0 0 (by simp)).symm

/-- Taking mates is additive. -/
theorem rightMate_add (f g : X ⟶ Y) :
    rightMate X X' Y Y' (f + g) = rightMate X X' Y Y' f + rightMate X X' Y Y' g := by
  symm
  apply eq_rightMate_of_coevaluation
  simp [coevaluation_rightMate]

/-- Taking mates commutes with finite sums. -/
theorem rightMate_sum {J : Type*} (s : Finset J) (f : J → (X ⟶ Y)) :
    rightMate X X' Y Y' (∑ j ∈ s, f j) = ∑ j ∈ s, rightMate X X' Y Y' (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [rightMate_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, rightMate_add, ih]

variable {k : Type*} [Semiring k] [Linear k C] [MonoidalLinear k C]

/-- Taking mates commutes with scalars. -/
theorem rightMate_smul (c : k) (f : X ⟶ Y) :
    rightMate X X' Y Y' (c • f) = c • rightMate X X' Y Y' f := by
  symm
  apply eq_rightMate_of_coevaluation
  simp [coevaluation_rightMate]

end Additive

section Tensor

variable {X X' Y Y' : C} [ExactPairing X X'] [ExactPairing Y Y']

/-- For the tensor pairings, the mate of `f ▷ U` is `U' ◁` the mate of `f`. -/
theorem rightMate_whiskerRight (f : X ⟶ Y) (U U' : C) [ExactPairing U U'] :
    rightMate (X ⊗ U) (U' ⊗ X') (Y ⊗ U) (U' ⊗ Y') (f ▷ U) = U' ◁ rightMate X X' Y Y' f :=
  (ExactPairing.AreMates.whiskerRight (X₃ := U) (Y₃ := U')
    (f := f) (g := rightMate X X' Y Y' f) (rightMate_evaluation _ _ _ _ f).symm).right_eq

/-- For the tensor pairings, the mate of `Z ◁ g` is the mate of `g` whiskered by `Z'`. -/
theorem rightMate_whiskerLeft (Z Z' : C) [ExactPairing Z Z'] (g : X ⟶ Y) :
    rightMate (Z ⊗ X) (X' ⊗ Z') (Z ⊗ Y) (Y' ⊗ Z') (Z ◁ g) = rightMate X X' Y Y' g ▷ Z' :=
  (ExactPairing.AreMates.whiskerLeft (X₃ := Z) (Y₃ := Z')
    (f := g) (g := rightMate X X' Y Y' g) (rightMate_evaluation _ _ _ _ g).symm).right_eq

variable (X X')

/-- For the tensor pairings, the mate of an associator is an associator. -/
theorem rightMate_associator_hom (U U' W W' : C) [ExactPairing U U'] [ExactPairing W W'] :
    rightMate ((X ⊗ U) ⊗ W) (W' ⊗ (U' ⊗ X')) (X ⊗ (U ⊗ W)) ((W' ⊗ U') ⊗ X')
      (α_ X U W).hom = (α_ W' U' X').hom :=
  CatLib.exactPairing_mate_associator

/-- For the tensor pairings, the mate of an inverse associator is an inverse associator. -/
theorem rightMate_associator_inv (U U' W W' : C) [ExactPairing U U'] [ExactPairing W W'] :
    rightMate (X ⊗ (U ⊗ W)) ((W' ⊗ U') ⊗ X') ((X ⊗ U) ⊗ W) (W' ⊗ (U' ⊗ X'))
      (α_ X U W).inv = (α_ W' U' X').inv :=
  (ExactPairing.AreMates.inv (f := α_ X U W) (g := α_ W' U' X')
    ExactPairing.areMates_associator).right_eq

/-- The mate of an inverse right unitor is a left unitor. -/
theorem rightMate_rightUnitor_inv :
    rightMate X X' (X ⊗ 𝟙_ C) (𝟙_ C ⊗ X') (ρ_ X).inv = (λ_ X').hom :=
  (ExactPairing.AreMates.inv (f := ρ_ X) (g := (λ_ X').symm)
    ExactPairing.areMates_rightUnitor).right_eq

/-- The mate of a left unitor is an inverse right unitor. -/
theorem rightMate_leftUnitor_hom :
    rightMate (𝟙_ C ⊗ X) (X' ⊗ 𝟙_ C) X X' (λ_ X).hom = (ρ_ X').inv :=
  ExactPairing.areMates_leftUnitor.right_eq

/-- The mate of an inverse left unitor is a right unitor. -/
theorem rightMate_leftUnitor_inv :
    rightMate X X' (𝟙_ C ⊗ X) (X' ⊗ 𝟙_ C) (λ_ X).inv = (ρ_ X').hom :=
  (ExactPairing.AreMates.inv (f := λ_ X) (g := (ρ_ X').symm)
    ExactPairing.areMates_leftUnitor).right_eq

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
