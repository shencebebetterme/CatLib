/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 23:03:53 +08:00
-/
import CatLib.TensorCategory.Center.Diagonal

open CategoryTheory MonoidalCategory Limits CatLib CenterDiagonal

#check mono_component
#check epi_component
#check tensor_isZero
#check central_isZero
#check subquotient_isZero
#check offDiagonal_isZero
#check not_dominant
#check offDiagonal_isZero_of_dominant

variable {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C]
    [MonoidalPreadditive C] {ι : Type*} {A : ι → C} [HasBiproduct A]

example (e : 𝟙_ C ≅ ⨁ A) {i j : ι} (hij : i ≠ j) {X : C} (Z : Center C)
    (h : IsSubquotientOf X Z.1) : IsZero ((A i ⊗ X) ⊗ A j) :=
  offDiagonal_isZero e hij ⟨Z, h⟩

example (e : 𝟙_ C ≅ ⨁ A) {i j : ι} (hij : i ≠ j) (X : C)
    (h : ¬ IsZero ((A i ⊗ X) ⊗ A j)) : ¬ IsDominant (Center.forget C) :=
  fun d => h (offDiagonal_isZero_of_dominant e hij d X)

#print axioms mono_component
#print axioms epi_component
#print axioms tensor_isZero
#print axioms central_isZero
#print axioms subquotient_isZero
#print axioms not_dominant
#print axioms offDiagonal_isZero
#print axioms offDiagonal_isZero_of_dominant
