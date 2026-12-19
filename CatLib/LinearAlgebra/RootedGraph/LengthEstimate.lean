/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:07:50 +08:00
-/
module

public import CatLib.LinearAlgebra.RootedGraph.Recurrence

/-! # A tail length bound from a lower bound for the invariant -/

@[expose] public section
noncomputable section
namespace CatLib.RootedGraph
open Finset Matrix CyclotomicMean
open scoped Classical
set_option maxHeartbeats 800000
universe u
variable (G : RootedGraph.{u})
set_option backward.isDefEq.respectTransparency false
/-- Bernoulli's inequality suffices after squaring the growth estimate. -/
theorem length_estimate {x : ℂ} {n q D C : ℕ} (hq : 0 < q)
    (gap : 2 + 1/(q:ℝ) ≤ ‖x‖)
    (last : (G.tail (n+1)).characteristic x = 0)
    (base : ‖G.characteristic x‖ ≤ (D:ℝ))
    (lower : 1 ≤ ‖G.invariant x‖ * (C:ℝ)) :
    n ≤ D^2 * C * q := by
  let a := fun j => (G.tail j).characteristic x
  let r := 1 + 1/(q:ℝ)
  have big : 1 ≤ r := le_add_of_nonneg_right (by positivity)
  have growth : r^n * ‖a n‖ ≤ D :=
    (reverse_growth (by positivity) gap a (G.characteristic_step x) n last).2.trans base
  have step : (n:ℝ)/q ≤ (r^n)^2 := by
    have e : 1 + n * (1/(q:ℝ)) ≤ r^n :=
      one_add_mul_le_pow (by linarith [show 0 < 1/(q:ℝ) by positivity]) _
    rw [← mul_one_div]
    nlinarith [one_le_pow₀ big (n := n)]
  rw [G.invariant_end n last,norm_pow] at lower
  have le : (n:ℝ)/q ≤ (D:ℝ)^2 * C := by
    calc
      _ ≤ (r^n)^2 := step
      _ ≤ (r^n)^2 * (‖a n‖^2 * C) := le_mul_of_one_le_right (sq_nonneg _) lower
      _ = (r^n * ‖a n‖)^2 * C := by rw [mul_pow,mul_assoc]
      _ ≤ _ := by
        have hr : 0 ≤ r := zero_le_one.trans big
        gcongr
  exact_mod_cast (div_le_iff₀ (Nat.cast_pos.mpr hq)).mp le
end CatLib.RootedGraph
