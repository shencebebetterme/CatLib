/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:48:49 +08:00
-/
import CatLib.Modular.WZW.CharacterSeparation

/-! # Formal triangularity and separation in all types -/

open CatLib.WZW
open scoped Classical
noncomputable section
variable {t : DynkinType} {k : ℕ}

example (a : Weight t k) :
    ∃ c : Weight t k → ℂ, c a = 1 ∧
      (∀ b, b ≠ a → t.height a.degree ≤ t.height b.degree → c b = 0) ∧
      a.actualCharacter = ∑ b, c b • t.characterBasis k b :=
  a.actualCharacter_triangular

example {b c : Weight .G₂ k} (h : b ≠ c) :
    ∃ a : Weight .G₂ k, a.actualCharacter b ≠ a.actualCharacter c :=
  Weight.exists_character_ne h

example : IsUnit (t.actualCharacterMatrix k) := t.actualCharacterMatrix_isUnit k

#print axioms Weight.character_triangular
#print axioms Weight.actualCharacter_separates
#print axioms DynkinType.actualCharacterMatrix_isUnit
