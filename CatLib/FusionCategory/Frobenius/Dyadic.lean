/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 21:04:49 +08:00
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-! # Removing a uniform multiplicative error by repeated squaring

For the tensor power step of §6 of Hexagon 2612.01644v2, the subsequence
of powers of two suffices. The two estimates on a sequence of sizes give
nested intervals for its exponential growth rate, even if some term is zero.
-/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius
open scoped NNReal

/-- A factor independent of the tensor exponent disappears on comparing
growth rates. -/
theorem le_of_dyadic_bound {x y : ℝ≥0} (K : ℝ≥0)
    (h : ∀ n : ℕ, x ^ (2 ^ n : ℕ) ≤ K * y ^ (2 ^ n : ℕ)) : x ≤ y := by
  by_cases hy : y = 0
  · simpa [hy] using h 0
  by_contra! gt
  have hr := (one_lt_div (pos_of_ne_zero hy)).mpr gt
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt K hr
  have hle : m ≤ 2 ^ m := (Nat.lt_two_pow_self (n := m)).le
  apply (hm.trans_le (pow_le_pow_right₀ hr.le hle)).not_ge
  rw [div_pow, div_le_iff₀ (pow_pos (pos_of_ne_zero hy) _)]
  exact h _

namespace Dyadic
variable (K : ℝ≥0) (a : ℕ → ℝ≥0)

def root (n : ℕ) (x : ℝ≥0) := x ^ ((↑(2 ^ n : ℕ) : ℝ)⁻¹)

private lemma root_pow (n : ℕ) (x : ℝ≥0) : root n x ^ (2 ^ n : ℕ) = x :=
  NNReal.rpow_inv_natCast_pow _ (by positivity)

/-- Infimum of the upper endpoints for the exponential rate. -/
def rate : ℝ≥0 := ⨅ n, root n (K * a n)

theorem rate_pow_le (n : ℕ) : rate K a ^ (2 ^ n : ℕ) ≤ K * a n := by
  have h : rate K a ≤ root n (K * a n) := ciInf_le (OrderBot.bddBelow _) n
  exact (pow_le_pow_left₀ bot_le h _).trans_eq (root_pow _ _)

/-- If multiplication agrees with squaring within a uniform factor `K ≥ 1`,
each term is also bounded above by the corresponding power times `K`. -/
theorem le_rate_pow (hk : 1 ≤ K)
    (up : ∀ n, a (n+1) ≤ K * (a n)^2) (lo : ∀ n, (a n)^2 ≤ K * a (n+1))
    (n : ℕ) : a n ≤ K * rate K a ^ (2 ^ n : ℕ) := by
  have hK : 0 < K := one_pos.trans_le hk
  have mono : Monotone (fun i ↦ root i (a i / K)) := by
    apply monotone_nat_of_le_succ
    intro i
    apply (pow_le_pow_iff_left₀ (by simp) (by simp) (show (2:ℕ)^(i+1) ≠ 0 by positivity)).mp
    rw [root_pow, pow_succ, pow_mul, root_pow, div_pow, pow_two K, ← div_div]
    exact div_le_div_of_nonneg_right ((div_le_iff₀' hK).mpr (lo i)) hK.le
  have anti : Antitone (fun i ↦ root i (K * a i)) := by
    apply antitone_nat_of_succ_le
    intro i
    apply (pow_le_pow_iff_left₀ (by simp) (by simp) (show (2:ℕ)^(i+1) ≠ 0 by positivity)).mp
    rw [root_pow, pow_succ, pow_mul, root_pow, mul_pow, pow_two K, mul_assoc]
    exact mul_le_mul_of_nonneg_left (up i) hK.le
  have mid (m : ℕ) : root m (a m / K) ≤ root m (K * a m) := by
    apply (pow_le_pow_iff_left₀ (by simp) (by simp) (show (2:ℕ)^m ≠ 0 by positivity)).mp
    rw [root_pow, root_pow]
    exact (div_le_self bot_le hk).trans (le_mul_of_one_le_left bot_le hk)
  have hh : root n (a n / K) ≤ rate K a :=
    le_ciInf fun j ↦ (mono (le_max_left n j)).trans
      ((mid _).trans (anti (le_max_right n j)))
  rw [← div_le_iff₀' hK, ← root_pow n (a n / K)]
  exact pow_le_pow_left₀ bot_le hh _

end Dyadic
end CatLib.Frobenius
