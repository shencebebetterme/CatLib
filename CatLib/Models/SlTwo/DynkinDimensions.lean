/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 12:04:18 +08:00
-/
module

public import CatLib.Models.SlTwo.ModuleGraphs
public import CatLib.FusionCategory.Frobenius.DynkinAngles

/-! # Quantum integers as polynomials in the Dynkin eigenvalue

At every positive level the fundamental quantum dimension is the
Perron eigenvalue of the associated diagram. The two exceptional
Racah calculations use the same initial segment of the recurrence.
-/

@[expose] public section
namespace CatLib.SlTwo

theorem qNumber_two_dynkin {k : ℕ} (hk : 1 ≤ k) :
    qNumber k 2 = RootedGraph.Dynkin.value (k+2) := by
  have h := (SU2.data k).spinHalf_dim hk
  rw [RecouplingData.spinHalf,(SU2.data k).line_fpDim] at h
  exact (qNumber_succ k (⟨1,Nat.lt_succ_of_le hk⟩ : Weight k)).trans h

theorem qNumber_step (k n : ℕ) : qNumber k (n+2) =
    qNumber k 2 * qNumber k (n+1) - qNumber k n := by
  have h := qNumber_add_mul_add k 1 1 n
  rw [show 1+n = n+1 by omega,show 1+1+n = n+2 by omega,qNumber_one,one_mul,one_mul] at h
  linarith

variable (k : ℕ)

theorem qNumber_three : qNumber k 3 = qNumber k 2 ^ 2 - 1 := by
  rw [qNumber_step k 1, qNumber_one]
  ring

theorem qNumber_four : qNumber k 4 = qNumber k 2 ^ 3 - 2 * qNumber k 2 := by
  rw [qNumber_step k 2, qNumber_three]
  ring

theorem qNumber_five : qNumber k 5 = qNumber k 2 ^ 4 - 3 * qNumber k 2 ^ 2 + 1 := by
  rw [qNumber_step k 3, qNumber_three, qNumber_four]
  ring

theorem qNumber_six :
    qNumber k 6 = qNumber k 2 ^ 5 - 4 * qNumber k 2 ^ 3 + 3 * qNumber k 2 := by
  rw [qNumber_step k 4, qNumber_four, qNumber_five]
  ring

end CatLib.SlTwo
