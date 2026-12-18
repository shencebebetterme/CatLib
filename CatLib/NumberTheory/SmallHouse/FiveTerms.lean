/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 05:04:06 +08:00
-/
module

public import CatLib.NumberTheory.SmallHouse.FourTerms

/-! # Excluding five equal nonzero coefficients -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean.Harmonic
open Finset Filter Topology Polynomial
open scoped Classical
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {p : ℕ} {u v : ℂ}

namespace Modes
variable (h : Modes p u v)
include h

private theorem mode_mean : ∑ k ∈ range p, tone u 1 k = 0 := by
  rw [tone_sum h.left.pow_eq_one,ite_eq_right (h.left.ne_one h.prime.one_lt)]

private theorem mode_cube : ∑ k ∈ range p, tone u 1 k ^ 3 = 0 := by
  have big := h.large
  have r : (u^3)^p = 1 := by rw [pow_right_comm,h.left.pow_eq_one,one_pow]
  simp_rw [tone_cube h.norm norm_one]
  rw [sum_add_distrib,← mul_sum,h.mode_mean,tone_sum r,
    ite_eq_right (h.left.pow_ne_one_of_pos_of_lt (by decide) (by omega : 3 < p))]
  ring

private theorem mix21 : 0 ≤ ∑ k ∈ range p, tone u 1 k ^2 * tone v 1 k := by
  simp_rw [tone_square h.norm norm_one,add_mul]
  rw [sum_add_distrib,← mul_sum,h.flip.mode_mean,
    inner h.prime.pos h.double.left.pow_eq_one h.right.pow_eq_one]
  simp only [one_pow,map_one,mul_one,Complex.one_re]
  positivity

private theorem mix31_pos : 0 ≤ ∑ k ∈ range p, tone u 1 k ^3 * tone v 1 k := by
  rw [h.mix31 norm_one 1]
  simp only [one_pow,map_one,mul_one,Complex.one_re]
  positivity

theorem five_impossible (pl : 17 ≤ p)
    (bound : ∀ k < p, k ≠ 0 → |1 + (tone u 1 k + tone v 1 k)| ≤ 76/33) : False := by
  let f (k) := tone u 1 k + tone v 1 k
  have one : ∑ k ∈ range p, f k = 0 := by
    simp only [f,sum_add_distrib,h.mode_mean,h.flip.mode_mean,add_zero]
  have two : ∑ k ∈ range p, f k ^2 = 4*p := h.second norm_one norm_one
  have three : 0 ≤ ∑ k ∈ range p, f k ^3 := by
    have poly (a b : ℝ) : (a+b)^3 = a^3+b^3+3*(a^2*b)+3*(b^2*a) := by ring
    simp only [f,poly,sum_add_distrib,← mul_sum,h.mode_cube,h.flip.mode_cube]
    linarith [h.mix21,h.flip.mix21]
  have four : 36*p ≤ ∑ k ∈ range p, f k ^4 := by
    unfold f
    rw [h.fourth norm_one norm_one]
    linarith [h.mix31_pos,h.flip.mix31_pos]
  have upper := omitted (fun k => 1 + f k) h.prime.pos bound
    (show |1+f 0| ≤ 5 by norm_num [f,tone]) (by norm_num)
  have poly (a : ℝ) : (1+a)^4 = 1+4*a+6*a^2+4*a^3+a^4 := by ring
  have sqr (a : ℝ) : (1+a)^2 = 1+2*a+a^2 := by ring
  simp only [poly,sqr,sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,one,two] at upper
  linarith [show (17:ℝ) ≤ p by exact_mod_cast pl]

end Modes

end CatLib.CyclotomicMean.Harmonic
