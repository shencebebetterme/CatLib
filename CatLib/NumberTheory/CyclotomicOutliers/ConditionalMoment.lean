/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 12:54:15 +08:00
-/
module

public import CatLib.NumberTheory.CyclotomicOutliers.Stabilizer

/-! # Conditional moments with a bounded number of exceptional conjugates -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean
open Finset
open scoped Classical
set_option maxHeartbeats 850000
variable {N M : ℕ} {x z : ℂ}
set_option backward.isDefEq.respectTransparency false
namespace Sample
variable (A : Sample N)

/-- Bounding the exceptional contribution by one after conditioning.
Each rational conjugate occurs equally often in the full sample. -/
theorem conditional_moment (hx : x ∈ R N) (hz : z ∈ R N) (unit : z^M = 1) (hm : 0 < M)
    {b B : ℝ} (hb : 0 ≤ b) (hB : 0 ≤ B) {K : ℕ}
    (bound : ∀ σ : Aut, ‖σ x‖ ≤ B) (few : (outliers b x).card ≤ K) (d : ℕ)
    (large : (K:ℝ) * M * B^d < (orbit x).card) :
    ∑ i ∈ A.fixing z, ‖A.g i (x^d)‖ ≤ (A.fixing z).card * (b^d + 1) := by
  let f := fun y : ℂ => if b < ‖y‖ then B^d else (0:ℝ)
  have orbit_sum : ∑ y ∈ orbit x, f y ≤ K * B^d := by
    unfold f
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr few) (by positivity)
  have nonneg (y : ℂ) : 0 ≤ f y := by unfold f; split <;> positivity
  have pos : 0 < ((orbit x).card:ℝ) := lt_of_le_of_lt (by positivity) large
  have err : (∑ i ∈ A.fixing z, f (A.g i x)) ≤ (A.fixing z).card := by
    apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => nonneg _))
    apply le_of_mul_le_mul_left _ pos
    rw [A.sum_orbit hx]
    have a : (A.size:ℝ) ≤ M * ((A.fixing z).card:ℝ) := by exact_mod_cast A.count_le hz unit hm
    refine (mul_le_mul a orbit_sum (sum_nonneg fun i _ => nonneg i) (by positivity)).trans ?_
    convert mul_le_mul_of_nonneg_right large.le (Nat.cast_nonneg (α := ℝ) (A.fixing z).card) using 1
    ring
  have e (i : Fin A.size) : ‖A.g i (x^d)‖ ≤ b^d + f (A.g i x) := by
    rw [map_pow,norm_pow]
    unfold f
    split
    · exact le_add_of_nonneg_of_le (by positivity) (pow_le_pow_left₀ (norm_nonneg _) (bound _) _)
    · rename_i small
      rw [add_zero]
      exact pow_le_pow_left₀ (norm_nonneg _) (not_lt.mp small) _
  refine (sum_le_sum fun i _ => e i).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_add,mul_one]
  exact add_le_add_right err _

end Sample
end CatLib.CyclotomicMean
