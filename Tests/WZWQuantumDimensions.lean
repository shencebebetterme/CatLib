/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 16:48:31 +08:00
-/
import CatLib.Modular.WZW.QuantumDimensions

open CatLib.WZW

example (a : Weight .E₈ 1) : a.qdim = 1 := by
  have e : a = Weight.vacuum .E₈ 1 := by
    revert a
    decide
  rw [e, Weight.qdim_vacuum]

example (k : ℕ) (a : Weight .G₂ k) :
    a.rootValue (DynkinType.G₂.simplePositive 1) = ((a.val 1 : ℝ) + 1) / 3 := by
  rw [Weight.rootValue_simple]
  norm_num [DynkinType.d, DynkinType.lacing]

example (t : DynkinType) (k : ℕ) (a : Weight t k) : 0 < a.qdim := a.qdim_pos

#print axioms Weight.qdim_pos
#print axioms Weight.quantumProduct_eq_qdim
#print axioms Weight.quantumFactor_ne_zero
