/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 00:43:12 +08:00
-/
module

public import CatLib.Models.WZW.OddOrthogonal.SineRoot

/-! # The sign on the square root in the orthogonal progression -/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeB
open Finset Real
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
variable {n t b l : ℕ}

namespace Progression

def rank (l t : ℕ) := (8*l+2)*t + 2*l+1
local notation "a" => 4*t+1
local notation "k" => 4*l+1
local notation "r" => rank l t

theorem twice (l t : ℕ) : 2*rank l t = (4*t+1)*(4*l+1)+1 := by unfold rank; ring

theorem half (l t : ℕ) : rank l t = ((4*t+1)*l+t)+((4*t+1)*l+t)+1 := by unfold rank; ring

theorem zone {d v : ℕ} (lo : v*n < d) (hi : d < (v+1)*n) :
    0 < (-1:ℝ)^v * sin (π*d/n) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hi)
  have u : (v:ℝ)*n < d := by exact_mod_cast lo
  have w : (d:ℝ) < (v+1:ℝ)*n := by exact_mod_cast hi
  rw [← sin_sub_nat_mul_pi]
  apply sin_pos_of_pos_of_lt_pi
  · rw [sub_pos,lt_div_iff₀ (by positivity)]
    convert mul_lt_mul_of_pos_left u pi_pos using 1
    ring
  rw [sub_lt_iff_lt_add,div_lt_iff₀ (by positivity)]
  convert mul_lt_mul_of_pos_left w pi_pos using 1
  ring

def factor (l t j : ℕ) := 2*sin (π*((4*l+1:ℕ)*(↑(j+1:ℕ):ℝ))/rank l t)

theorem first {s j : ℕ} (small : s ≤ l) (left : j < 2*t) :
    0 < factor l t ((a)*s+j) := by
  have lo : 2*s*(r) < (k)*((a)*s+j+1) := by
    have h : 0 ≤ (k)*j := Nat.zero_le _
    nlinarith [congrArg (s * ·) (twice l t)]
  have hi : (k)*((a)*s+j+1) < (2*s+1)*(r) := by
    have u := Nat.mul_le_mul_left (k) (show j+1 ≤ 2*t by omega)
    nlinarith [congrArg (s * ·) (twice l t),twice l t]
  have e := zone lo hi
  rw [pow_mul,neg_sq,one_pow,one_pow,one_mul,Nat.cast_mul] at e
  exact mul_pos (by norm_num) e

theorem second {s j : ℕ} (small : s < l) (mid : 2*t ≤ j) (right : j < (a)) :
    factor l t ((a)*s+j) < 0 := by
  have lo : (2*s+1)*(r) < (k)*((a)*s+j+1) := by
    have u := Nat.mul_le_mul_left (k) mid
    nlinarith [congrArg (s * ·) (twice l t),twice l t]
  have hi : (k)*((a)*s+j+1) < (2*s+1+1)*(r) := by
    have u := Nat.mul_le_mul_left (k) (show j+1 ≤ (a) by omega)
    nlinarith [congrArg (s * ·) (twice l t),twice l t]
  have e := zone lo hi
  rw [pow_succ,pow_mul,neg_sq,one_pow,one_pow,one_mul,neg_one_mul,neg_pos,Nat.cast_mul] at e
  exact mul_neg_of_pos_of_neg (by norm_num) e

theorem block {s : ℕ} (small : s < l) :
    (∏ j ∈ range (4*t+1), factor l t ((a)*s+j)) < 0 := by
  rw [show range (4*t+1) = range (2*t+(2*t+1)) by congr 1; omega,prod_range_add]
  apply mul_neg_of_pos_of_neg
  · exact prod_pos fun j hj => first small.le (mem_range.mp hj)
  rw [prod_range_succ]
  apply mul_neg_of_pos_of_neg
  · refine paired_product _ t ?_
    intro i hi
    exact mul_pos_of_neg_of_neg (second small (by omega) (by omega))
      (second small (by omega) (by omega))
  exact second small (by omega) (by omega)

theorem blocks (even : Even l) : 0 < ∏ j ∈ range ((a)*l+t), factor l t j := by
  have u (s : ℕ) (hs : s ≤ l) :
      0 < (-1:ℝ)^s * ∏ j ∈ range ((a)*s), factor l t j := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [Nat.mul_succ,prod_range_add,pow_succ,mul_mul_mul_comm]
      exact mul_pos (ih (by omega)) (mul_pos_of_neg_of_neg (by norm_num) (block (by omega)))
  rw [prod_range_add]
  apply mul_pos
  · simpa [even.neg_one_pow] using u l le_rfl
  exact prod_pos fun j hj => first le_rfl (by have := mem_range.mp hj; omega)

theorem root_fixed (hn : 2 ≤ (r)) (even : Even l) (σ : ℂ ≃+* ℂ)
    (h : onRoots σ (r) ((k)+8*(r))) : σ (√(r) : ℂ) = (√(r) : ℂ) := by
  let m := (a)*l+t
  let x := ∏ j ∈ range m, factor l t j
  have e : σ (√(r) : ℂ) = x := by
    rw [← sine_root (half l t),Complex.ofReal_prod,map_prod]
    unfold x
    rw [Complex.ofReal_prod]
    refine prod_congr rfl fun j _ => ?_
    rw [Complex.ofReal_mul,Complex.ofReal_ofNat,map_mul,map_ofNat,substitute_root hn σ (by omega) h]
    rw [factor,Complex.ofReal_mul,Complex.ofReal_ofNat]
  have p : 0 < x := blocks even
  have sq : (x:ℂ)^2 = (↑(r):ℂ) := by
    rw [← e,← map_pow,← Complex.ofReal_pow,Real.sq_sqrt (by positivity),Complex.ofReal_natCast,
      map_natCast]
  rw [e]
  congr 1
  exact (Real.sqrt_eq_iff_eq_sq (by positivity) p.le).mpr (by exact_mod_cast sq.symm) |>.symm

end Progression
end CatLib.WZW.TypeB
