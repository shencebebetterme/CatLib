/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:55:56 +08:00
-/
import CatLib.HopfAlgebra.Quantum.WeylOffDiagonal

/-! # Arbitrary-node conjugation, including a single edge -/

open CatLib CatLib.QuantumGroup CatLib.QuantumGroup.Lusztig
open CatLib.QuantumGroup.Lusztig.WeightModule
noncomputable section

variable {k ι : Type} [Field k] {D : Datum k ι} {X : WeightModule D} {i j : ι}
  (hX : X.HasIntegralWeights)

example (hij : i ≠ j) (h : D.A i j = 0) (s : Half) (n : ℕ) :
    (Weyl.equiv X i hX).conj (X.obj.ρ (dp D s j n)) = X.obj.ρ (dp D s j n) := by
  rw [Weyl.conj_dp, reflectedDP_of_zero D hij h]

example (hij : i ≠ j) (h : D.A i j = -1) :
    reflectedDP D i .pos j 1 =
      dp D .pos j 1 * dp D .pos i 1 +
        (-weight (D.param i) (-1)) • (dp D .pos i 1 * dp D .pos j 1) := by
  have e : D.mult i j = 1 := by simp [Datum.mult,h]
  simp [reflectedDP, hij, e, Finset.sum_range_succ, add_comm]

example (hij : i ≠ j) (h : D.A i j = -1) :
    reflectedDP D i .neg j 1 =
      dp D .neg i 1 * dp D .neg j 1 +
        (-weight (D.param i) 1) • (dp D .neg j 1 * dp D .neg i 1) := by
  have e : D.mult i j = 1 := by simp [Datum.mult,h]
  simp [reflectedDP, hij, e, Finset.sum_range_succ]

#print axioms higherAdjoint_expansion
#print axioms Weyl.offset_eq
#print axioms Weyl.adjoint_pos
#print axioms Weyl.adjoint_neg
#print axioms Weyl.conj_dp
#print axioms Weyl.conj_uniform
