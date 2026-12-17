/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 18:33:36 +08:00
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith

/-! # Real parts of powers on the unit circle -/
@[expose] public section
namespace CatLib

/-- The polynomial giving the real part of the j-th power of a point
on the unit circle from its real part. -/
def cosinePower : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, r => r
  | j+2, r => 2*r*cosinePower (j+1) r - cosinePower j r

/-- On a unit-modulus twist, these polynomials recover ordinary complex
power moments by taking real parts. -/
theorem cosinePower_re (z : ℂ) (hz : Complex.normSq z = 1) (j : ℕ) :
    cosinePower j z.re = (z^j).re := by
  have quad : z^2 + 1 = ((2*z.re : ℝ) : ℂ)*z := by
    apply Complex.ext
    · simp [pow_two, Complex.mul_re, Complex.normSq_apply] at hz ⊢
      linarith
    · simp [pow_two, Complex.mul_im]
      ring
  induction j using Nat.twoStepInduction with
  | zero => simp [cosinePower]
  | one => simp [cosinePower]
  | more j hj hj' =>
    have recurrence : z^(j+2) + z^j = ((2*z.re : ℝ) : ℂ) * z^(j+1) := by
      linear_combination z^j*quad
    have eqn := congrArg Complex.re recurrence
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] at eqn
    rw [cosinePower, hj', hj]
    linarith

end CatLib
