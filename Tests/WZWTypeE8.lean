/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:23:50 +08:00
-/
import CatLib.Modular.WZW.TypeE8Final

open CatLib CatLib.WZW CategoryTheory

noncomputable section

example (k : ℕ) : (DynkinType.E₈.longestAction k).SurvivingClosed := TypeE8.closed k

example (k : ℕ) : ModularTensorCategory ℂ (TypeE8.closed k).Supported := TypeE8.modular k

example (k : ℕ) (a : Weight .E₈ k) : a.HasAlcoveCharacter := TypeE8.characters a

example (k : ℕ) (h : DynkinType.E₈.LongestAction k) (a : Weight .E₈ k) :
    h.dimension a = (a.qdim : ℂ) := TypeE8.dimension h a

#print axioms TypeE8.Row.probe_product
#print axioms TypeE8.Row.balancing
#print axioms TypeE8.Row.row_tests
#print axioms TypeE8.Before.positive
#print axioms TypeE8.Before.fork_support
#print axioms TypeE8.Before.critical_support
#print axioms TypeE8.Five.solve_support
#print axioms TypeE8.solve_critical
#print axioms TypeE8.solve_fork
#print axioms TypeE8.all_rows
#print axioms TypeE8.closed
#print axioms TypeE8.dimension
#print axioms TypeE8.characters
#print axioms TypeE8.modular
