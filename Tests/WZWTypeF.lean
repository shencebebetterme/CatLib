/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:27:25 +08:00
-/
import CatLib.Models.WZW.Exceptional

open CatLib CatLib.WZW CategoryTheory MonoidalCategory
noncomputable section

example (k : ℕ) : ModularTensorCategory ℂ (Model.quantumF4 k).C := inferInstance
example (k : ℕ) (a : Weight .F₄ k) : a.HasAlcoveCharacter := TypeF.characters a
example (k : ℕ) (a b c : Weight .F₄ k) :
    let m := Model.quantumF4 k
    DynkinType.F₄.verlinde k a b c =
      (Module.finrank ℂ (m.line c ⟶ m.line a ⊗ m.line b) : ℂ) :=
  Model.quantumF4_verlinde_finrank k a b c

#print axioms DynkinType.closed_balancing
#print axioms DynkinType.twist_tests
#print axioms tests_arc
#print axioms TypeF.early_occurs
#print axioms TypeF.solved_pair
#print axioms TypeF.solved_special
#print axioms TypeF.solved_critical
#print axioms TypeF.solved_layer
#print axioms TypeF.all_rows
#print axioms TypeF.vector_difference
#print axioms TypeF.closed
#print axioms TypeF.dimension
#print axioms TypeF.characters
#print axioms Model.quantumF4
#print axioms Model.quantumF4_normalizedS
#print axioms Model.quantumF4_verlinde_finrank
