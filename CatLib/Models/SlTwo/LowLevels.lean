/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 09:39:22 +08:00
-/
module

public import CatLib.Models.SlTwo.Verlinde
public import CatLib.Models.SlTwo.LevelTwo
public import CatLib.Models.Fibonacci.ModularData

/-! # Fibonacci at level three and the Ising twist at level two -/

@[expose] public section
namespace CatLib.SlTwo
open Fibonacci.Label

/-- The level-three even weights in CatLib's Fibonacci order. -/
def fibonacciWeight : Fibonacci.Label → Weight 3
  | vacuum => 0
  | tau => 2

theorem fibonacciWeight_injective : Function.Injective fibonacciWeight := by
  intro i j
  cases i <;> cases j <;> decide

theorem fusion_fibonacci (i j l : Fibonacci.Label) :
    fusion 3 (fibonacciWeight i) (fibonacciWeight j) (fibonacciWeight l) =
      (Fibonacci.allowed i j l).toNat := by
  cases i <;> cases j <;> cases l <;> decide

private theorem qdim_two_level_three : qdim 3 2 = (1 + Real.sqrt 5) / 2 := by
  rw [qdim_eq_div_sin]
  norm_num
  rw [show Real.pi * 3 / 5 = Real.pi - 2 * (Real.pi / 5) by ring, Real.sin_pi_sub,
    Real.sin_two_mul, Real.cos_pi_div_five]
  have h := Real.sin_pos_of_pos_of_lt_pi (show 0 < Real.pi / 5 by positivity)
    (show Real.pi / 5 < Real.pi by linarith [Real.pi_pos])
  field_simp [h.ne']
  ring

/-- All four entries of the restricted S-matrix, in the vacuum normalization. -/
theorem sMatrix_fibonacci (i j : Fibonacci.Label) :
    (sMatrix 3 (fibonacciWeight i) (fibonacciWeight j) : ℂ) = Fibonacci.S i j := by
  have hv : (qdim 3 2 : ℂ) = Fibonacci.dimension tau := by
    rw [qdim_two_level_three]
    simp [Fibonacci.dimension, Fibonacci.u]
    ring
  cases i <;> cases j
  · simp [fibonacciWeight, Fibonacci.S, Fibonacci.dimension]
  · simpa [fibonacciWeight, Fibonacci.S] using hv
  · simpa [fibonacciWeight, Fibonacci.S] using hv
  · rw [sMatrix_eq_div_sin]
    change ((Real.sin (Real.pi * ((2 : ℝ) + 1) * (2 + 1) / (3 + 2)) /
      Real.sin (Real.pi / (3 + 2)) : ℝ) : ℂ) = -1
    rw [show Real.pi * ((2 : ℝ) + 1) * (2 + 1) / (3 + 2) =
      -(Real.pi / (3 + 2)) + 2 * Real.pi by ring, Real.sin_add_two_pi, Real.sin_neg]
    have h := Real.sin_pos_of_pos_of_lt_pi (show 0 < Real.pi / (3 + 2) by positivity)
      (show Real.pi / (3 + 2) < Real.pi by linarith [Real.pi_pos])
    simp [h.ne']

/-- The algebraic Fibonacci exchange phase has argument 3π/5. -/
theorem fibonacci_q_eq_exp : Fibonacci.q = Complex.exp (((3 * Real.pi / 5 : ℝ) : ℂ) * Complex.I) := by
  let u : ℝ := (Real.sqrt 5 - 1) / 2
  have hc : Real.cos (3 * Real.pi / 5) = -u / 2 := by
    rw [show 3 * Real.pi / 5 = Real.pi - 2 * (Real.pi / 5) by ring,
      Real.cos_pi_sub, Real.cos_two_mul, Real.cos_pi_div_five]
    dsimp [u]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  have hs : 0 < Real.sin (3 * Real.pi / 5) := Real.sin_pos_of_pos_of_lt_pi
    (by positivity) (by linarith [Real.pi_pos])
  have hr : Real.sqrt (4 - u^2) = 2 * Real.sin (3 * Real.pi / 5) := by
    apply (Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)).2
    have ht := Real.sin_sq_add_cos_sq (3 * Real.pi / 5)
    rw [hc] at ht
    nlinarith [ht]
  rw [Complex.exp_ofReal_mul_I, hc]
  change (-(u : ℂ) + Complex.I * (Real.sqrt (4 - u^2) : ℂ)) / 2 = _
  rw [hr]
  push_cast
  ring

/-- The even level-three Casimir twists agree with the chosen Fibonacci ribbon twists. -/
theorem twist_fibonacci (i : Fibonacci.Label) :
    twist 3 (fibonacciWeight i) = (Fibonacci.twist i : ℂ) := by
  cases i
  · simp [fibonacciWeight, Fibonacci.twist]
  · simp only [fibonacciWeight, Fibonacci.twist, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val,
      Units.val_mk0, fibonacci_q_eq_exp, ← Complex.exp_neg, ← Complex.exp_nat_mul]
    rw [twist_def]
    have he := Complex.exp_two_pi_mul_I
    calc
      _ = Complex.exp (2 * -(((3 * Real.pi / 5 : ℝ) : ℂ) * Complex.I) + 2 * Real.pi * Complex.I) := by
        congr 1
        norm_num
        ring
      _ = _ := by rw [Complex.exp_add, he, mul_one]; rfl

private theorem ising_spin_twist : (Ising.twist 2 : ℂ) = Ising.ζ := by
  simp [Ising.twist, Ising.twistExponent]
  rfl

/-- Level-two weight 1 has the cube of the spin twist in CatLib's Ising ribbon. -/
theorem twist_level_two_spin : twist 2 1 = (Ising.twist 2 : ℂ) ^ 3 := by
  rw [ising_spin_twist]
  rw [twist_def, Ising.ζ, ← Complex.exp_nat_mul]
  congr 1
  norm_num
  ring

/-- The matching level-two S-matrix does not identify the two spin twists. -/
theorem twist_level_two_spin_ne : twist 2 1 ≠ (Ising.twist 2 : ℂ) := by
  rw [twist_level_two_spin]
  rw [ising_spin_twist]
  intro h
  have hn : Ising.ζ ≠ 0 := Complex.exp_ne_zero _
  have h2 : Ising.ζ ^ 2 = 1 := mul_right_cancel₀ hn (by simpa [pow_succ] using h)
  have h8 : Ising.ζ ^ 8 = 1 := by rw [show 8 = 2 * 4 by decide, pow_mul, h2, one_pow]
  rw [Ising.ζ_pow_eight] at h8
  norm_num at h8

end CatLib.SlTwo
