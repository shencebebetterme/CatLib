/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:06:28 +08:00
-/
module

public import CatLib.LinearAlgebra.RootedGraph.TailDeterminant

/-! # Growth and a quadratic invariant for the tail recurrence -/

@[expose] public section
noncomputable section
namespace CatLib.RootedGraph
open Finset Matrix CyclotomicMean
open scoped Classical
set_option maxHeartbeats 800000
universe u
variable (G : RootedGraph.{u})
set_option backward.isDefEq.respectTransparency false
/-- Moving back from a zero, absolute values grow geometrically. -/
theorem reverse_growth {x : ℂ} {δ : ℝ} (pos : 0 ≤ δ) (gap : 2 + δ ≤ ‖x‖)
    (a : ℕ → ℂ) (step : ∀ j, a (j+2) = x * a (j+1) - a j) (n : ℕ) (zero : a (n+1) = 0) :
    ‖a 1‖ ≤ ‖a 0‖ ∧ (1+δ)^n * ‖a n‖ ≤ ‖a 0‖ := by
  induction n generalizing a with
  | zero => simp [zero]
  | succ n ih =>
    obtain ⟨prev,growth⟩ := ih (fun i => a (i+1)) (fun j => step (j+1)) zero
    change ‖a 2‖ ≤ ‖a 1‖ at prev
    have eq : x * a 1 = a 2 + a 0 := by rw [step 0,sub_add_cancel]
    have le := norm_add_le (a 2) (a 0)
    rw [← eq,norm_mul] at le
    have back : (1+δ)*‖a 1‖ ≤ ‖a 0‖ := by
      linarith [mul_le_mul_of_nonneg_right gap (norm_nonneg (a 1))]
    refine ⟨by nlinarith [norm_nonneg (a 1)],?_⟩
    rw [pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left growth (by positivity)).trans back

def invariant (x : ℂ) : ℂ :=
  G.characteristic x ^ 2 + G.grow.characteristic x ^ 2 -
    x * G.characteristic x * G.grow.characteristic x

theorem invariant_tail (n : ℕ) (x : ℂ) :
    G.invariant x = (G.tail n).invariant x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ih,tail_succ]
    unfold invariant
    rw [characteristic_grow]
    ring

theorem invariant_end (n : ℕ) {x : ℂ} (last : (G.tail (n+1)).characteristic x = 0) :
    G.invariant x = (G.tail n).characteristic x ^ 2 := by
  rw [G.invariant_tail n]
  rw [tail_succ] at last
  simp [invariant,last]

end CatLib.RootedGraph
