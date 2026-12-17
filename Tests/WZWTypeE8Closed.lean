/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 22:14:12 +08:00
-/
import CatLib.Modular.WZW.TypeE8Closed

/-! # Solved adjoint rows yield tensor closure -/

open CatLib CatLib.WZW DynkinType TypeE8 CategoryTheory MonoidalCategory
set_option backward.isDefEq.respectTransparency false

example : E₈.verlinde 2 (adjoint le_rfl) (adjoint le_rfl) (adjoint le_rfl) = 0 :=
  TypeE8.diagonal_two le_rfl rfl _ (adjoint_level _)

example {k : ℕ} (hk : 2 ≤ k) (h : ∀ a : Weight E₈ k, Solved hk a) :
    (E₈.longestAction k).SurvivingClosed := TypeE8.closed_of_solved hk h

#print axioms TypeE8.Solved.wall
#print axioms TypeE8.Solved.edge
#print axioms TypeE8.Solved.diagonal
#print axioms TypeE8.diagonalRetracts_of_solved
#print axioms TypeE8.closed_of_solved
