/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:29:10 +08:00
-/
import CatLib.Modular.WZW.DoubleEdgeAction

open CatLib.WZW CatLib.WZW.DynkinType CatLib.QuantumGroup.Lusztig.WeightModule.Weyl

example (n k : ℕ) (h : 2 ≤ n) : (B n h).LongestAction k :=
  (B n h).longestAction_of_lacing_le_two k le_rfl

example (n k : ℕ) (h : 2 ≤ n) : (C n h).LongestAction k :=
  (C n h).longestAction_of_lacing_le_two k le_rfl

example (k : ℕ) : F₄.LongestAction k := F₄.longestAction_of_ne_G₂ k (by decide)

#print axioms Transfers.double
#print axioms DynkinType.longestAction_of_ne_G₂
