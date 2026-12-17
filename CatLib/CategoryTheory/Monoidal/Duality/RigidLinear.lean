/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-! # Linear tensor adjunctions for an exact pairing -/

@[expose] public section
namespace CatLib

open CategoryTheory CategoryTheory.MonoidalCategory

variable (k : Type*) [Semiring k] {C : Type*} [Category* C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The left tensor adjunction of an exact pairing is linear over `k`. -/
def tensorLeftHomLinearEquiv (X Y Y' Z : C) [ExactPairing Y Y'] :
    (Y' ⊗ X ⟶ Z) ≃ₗ[k] (X ⟶ Y ⊗ Z) :=
  { tensorLeftHomEquiv X Y Y' Z with
    map_add' := by intro f g; simp [tensorLeftHomEquiv]
    map_smul' := by intro r f; simp [tensorLeftHomEquiv] }

/-- Moving the right tensor factor across Hom is linear as well. -/
def tensorRightHomLinearEquiv (X Y Y' Z : C) [ExactPairing Y Y'] :
    (X ⊗ Y ⟶ Z) ≃ₗ[k] (X ⟶ Z ⊗ Y') :=
  { tensorRightHomEquiv X Y Y' Z with
    map_add' := by intro f g; simp [tensorRightHomEquiv]
    map_smul' := by intro r f; simp [tensorRightHomEquiv] }

end CatLib
