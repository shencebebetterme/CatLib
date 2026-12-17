/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 14:18:58 +08:00
-/
import CatLib.FusionCategory.Symmetric.Detection
import CatLib.FusionCategory.Symmetric.OperatorRepresentation
import CatLib.FusionCategory.Symmetric.UniversalAlgebra

/-! # Detecting parameters and representing the quotient by the character radical -/

open CategoryTheory MonoidalCategory CatLib CatLib.OperatorFamily

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [SymmetricCategory C]

example (pos : IsPositiveSymmetric C) (X : C) (hx : ¬ Limits.IsZero X) :
    ∃ (W : ℕ → C) (S : OperatorSystem ℂ W) (χ : S.Character) (a : OperatorFamily W X),
      a ∈ S.space X ∧ ¬ χ.Equivalent a 0 :=
  pos.exists_detecting_character X hx

example (pos : IsPositiveSymmetric C) {W : ℕ → C} {S : OperatorSystem ℂ W} (χ : S.Character) :
    ∃ (A : C) (u : OperatorFamily W A), χ.IsUniversal u :=
  χ.exists_universal pos

#print axioms CommutingPair.words
#print axioms CommutingPair.system
#print axioms CommutingPair.countable_span
#print axioms OperatorSystem.exists_character
#print axioms OperatorSystem.Character.Equivalent.product
#print axioms exists_nonnilpotent_pair
#print axioms IsPositiveSymmetric.exists_detecting_character
#print axioms exists_finite_pairing
#print axioms OperatorSystem.Character.equivalent_iff_cupForm
#print axioms OperatorSystem.Character.exists_coordinates
#print axioms OperatorSystem.exists_family_on_biproduct
#print axioms OperatorSystem.Character.column_span
#print axioms OperatorSystem.Character.universal_of_coordinates
#print axioms OperatorSystem.Character.exists_universal
