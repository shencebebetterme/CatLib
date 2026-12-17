/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:49:53 +08:00
-/
import CatLib.Models.WZW.Exceptional

open CatLib CatLib.WZW CategoryTheory MonoidalCategory
noncomputable section

example (k : ℕ) : ModularTensorCategory ℂ (Model.quantumE6 k).C := inferInstance
example (k : ℕ) (a : Weight .E₆ k) : a.HasAlcoveCharacter := TypeE6.characters a
example (k : ℕ) (a b c : Weight .E₆ k) :
    let m := Model.quantumE6 k
    DynkinType.E₆.verlinde k a b c =
      (Module.finrank ℂ (m.line c ⟶ m.line a ⊗ m.line b) : ℂ) :=
  Model.quantumE6_verlinde_finrank k a b c

example (k : ℕ) : ModularTensorCategory ℂ (Model.quantumE7 k).C := inferInstance
example (k : ℕ) (a : Weight .E₇ k) : a.HasAlcoveCharacter := TypeE7.characters a
example (k : ℕ) (a b c : Weight .E₇ k) :
    let m := Model.quantumE7 k
    DynkinType.E₇.verlinde k a b c =
      (Module.finrank ℂ (m.line c ⟶ m.line a ⊗ m.line b) : ℂ) :=
  Model.quantumE7_verlinde_finrank k a b c

example (k : ℕ) : ModularTensorCategory ℂ (Model.quantumE8At k).C := inferInstance
example (k : ℕ) (a : Weight .E₈ k) : a.HasAlcoveCharacter := TypeE8.characters a
example (k : ℕ) (a b c : Weight .E₈ k) :
    let m := Model.quantumE8At k
    DynkinType.E₈.verlinde k a b c =
      (Module.finrank ℂ (m.line c ⟶ m.line a ⊗ m.line b) : ℂ) :=
  Model.quantumE8At_verlinde_finrank k a b c

#print axioms tests_arc_support
#print axioms tests_groups
#print axioms TypeE7.vector_collision
#print axioms TypeE7.solved_regular
#print axioms TypeE7.solved_critical
#print axioms TypeE7.solved_fork
#print axioms TypeE6.all_rows
#print axioms TypeE6.vector_difference
#print axioms TypeE6.closed
#print axioms TypeE6.dimension
#print axioms TypeE6.characters
#print axioms Model.quantumE6
#print axioms Model.quantumE6_normalizedS
#print axioms Model.quantumE6_verlinde_finrank
#print axioms TypeE7.all_rows
#print axioms TypeE7.vector_difference
#print axioms TypeE7.closed
#print axioms TypeE7.dimension
#print axioms TypeE7.characters
#print axioms Model.quantumE7
#print axioms Model.quantumE7_normalizedS
#print axioms Model.quantumE7_verlinde_finrank

#print axioms TypeE8.solve_critical
#print axioms TypeE8.solve_fork
#print axioms TypeE8.all_rows
#print axioms TypeE8.closed
#print axioms TypeE8.dimension
#print axioms TypeE8.characters
#print axioms TypeE8.modular
#print axioms Model.quantumE8At
#print axioms Model.quantumE8At_normalizedS
#print axioms Model.quantumE8At_verlinde_finrank
