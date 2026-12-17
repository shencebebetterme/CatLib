/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:21:17 +08:00
-/
import CatLib.Modular.WZW.LongestAction

open CatLib CatLib.WZW DynkinType

example (n k : ℕ) (h : 1 ≤ n) : (A n h).LongestAction k :=
  (A n h).longestAction_simply_laced k rfl

example (n k : ℕ) (h : 4 ≤ n) : (D n h).LongestAction k :=
  (D n h).longestAction_simply_laced k rfl

example (k : ℕ) : E₆.LongestAction k ∧ E₇.LongestAction k ∧ E₈.LongestAction k :=
  ⟨E₆.longestAction_simply_laced k rfl, E₇.longestAction_simply_laced k rfl,
    E₈.longestAction_simply_laced k rfl⟩

#print axioms reduced_independence
#print axioms word_eq_of_reduced
#print axioms transfers_of_reduced
#print axioms longestAction_of_edges
#print axioms longestAction_simply_laced
