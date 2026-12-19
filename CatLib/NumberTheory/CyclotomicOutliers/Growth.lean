/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 12:59:32 +08:00
-/
module

public import Mathlib.Analysis.SpecificLimits.Normed

/-! # An explicit power separating a polynomial from an exponential -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
/-- A block of m factors contributes at least m/a by Bernoulli's inequality.
Using L+1 blocks makes the resulting power of m exceed degree L. -/
def testPower (L q : ℕ) : ℕ := 4 * (L+2)^L * (4*q)^(L+1) * (L+1)

theorem block_growth {L m : ℕ} {a : ℝ} (ha : 0 < a)
    (big : 3 * ((L:ℝ)+2)^L * a^(L+1) < m) :
    3 * (((m*(L+1):ℕ):ℝ)+1)^L < (1+1/a)^(m*(L+1)) := by
  have hm : (0:ℝ) < m := lt_trans (by positivity) big
  have one : (1:ℝ) ≤ m := by exact_mod_cast Nat.succ_le_of_lt (Nat.cast_pos.mp hm)
  have le : ((m*(L+1):ℕ):ℝ)+1 ≤ m*((L:ℝ)+2) := by push_cast; nlinarith
  have lin : (m:ℝ)/a ≤ (1+1/a)^m := by
    refine le_trans ?_ (one_add_mul_le_pow (by linarith [one_div_pos.mpr ha]) m)
    rw [← mul_one_div]
    linarith
  calc
    _ ≤ 3 * ((m:ℝ)*((L:ℝ)+2))^L := by gcongr
    _ < ((m:ℝ)/a)^(L+1) := by
      rw [div_pow,lt_div_iff₀ (by positivity),mul_pow,pow_succ (m:ℝ)]
      convert mul_lt_mul_of_pos_left big (pow_pos hm L) using 1
      ring
    _ ≤ _ := by rw [pow_mul]; gcongr

theorem testPower_gap (L : ℕ) {q : ℕ} (hq : 0 < q) :
    ((testPower L q:ℝ)+1)^L * (4^(testPower L q)+1+1) <
      (4+1/(q:ℝ))^(testPower L q) := by
  let d := testPower L q
  have e : 3 * ((d:ℝ)+1)^L < (1+1/(4*(q:ℝ)))^d := by
    apply block_growth (by positivity)
    push_cast
    gcongr
    norm_num
  have four : (1:ℝ) ≤ 4^d := one_le_pow₀ (by norm_num)
  rw [show 4+1/(q:ℝ) = (1+1/(4*(q:ℝ)))*4 by field_simp,mul_pow]
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_right e (by positivity : (0:ℝ) < 4^d))
  rw [mul_comm 3,mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
end CatLib.CyclotomicMean
