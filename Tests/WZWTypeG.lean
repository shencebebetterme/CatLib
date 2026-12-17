/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:14:18 +08:00
-/
import CatLib.Models.WZW.Exceptional

open CatLib CatLib.WZW CategoryTheory MonoidalCategory
noncomputable section

example (k : ℕ) : ModularTensorCategory ℂ (Model.quantumG2 k).C := inferInstance
example (k : ℕ) (a : Weight .G₂ k) : a.HasAlcoveCharacter := TypeG.characters a
example (k : ℕ) (a b c : Weight .G₂ k) :
    let m := Model.quantumG2 k
    DynkinType.G₂.verlinde k a b c =
      (Module.finrank ℂ (m.line c ⟶ m.line a ⊗ m.line b) : ℂ) :=
  Model.quantumG2_verlinde_finrank k a b c

#print axioms DynkinType.closed_balancing
#print axioms DynkinType.twist_tests
#print axioms TypeG.shift_test
#print axioms TypeG.vector_difference
#print axioms TypeG.closed
#print axioms TypeG.dimension
#print axioms TypeG.characters
#print axioms Model.quantumG2
#print axioms Model.quantumG2_normalizedS
#print axioms Model.quantumG2_verlinde_finrank
