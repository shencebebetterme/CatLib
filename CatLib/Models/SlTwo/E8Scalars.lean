/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 11:43:38 +08:00
-/
module

public import CatLib.Models.SlTwo.E8Coefficients
import Mathlib.Tactic.LinearCombination

/-! # The multiplication vector for the E₈ extension

The channels to the tensor unit are fixed first. The three independent
rows of the recoupling equations only involve the squares of the other
two coefficients. Hence both square roots may be chosen independently.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.SU2.E8
open Racah
set_option maxHeartbeats 800000

local notation "x" => qNumber 28 2

/-- Common dimension of weights 10 and 18. -/
def dim : ℝ := qNumber 28 11
def invRoot : ℝ := (Real.sqrt dim)⁻¹
theorem dim_pos : 0 < dim := qNumber_pos 28 11 (by decide) (by decide)

theorem dim_ten : qdim 28 10 = dim := (qNumber_succ 28 10).symm

theorem dim_eighteen : qdim 28 18 = dim := by
  rw [← dim_ten, qdim_eq_div_sin, qdim_eq_div_sin]
  norm_num
  rw [show Real.pi * 19 / 30 = Real.pi - Real.pi * 11 / 30 by ring, Real.sin_pi_sub]

theorem dim_top : qdim 28 28 = 1 := by
  rw [qdim_eq_div_sin]
  norm_num
  rw [show Real.pi * 29 / 30 = Real.pi - Real.pi / 30 by ring, Real.sin_pi_sub]
  exact div_self (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne'

def centerTen : ℝ := x^6/3 - 2*x^4 + 7*x^2/3 + 11/6
def centerEighteen : ℝ := 3*x^6/5 - 22*x^4/5 + 41*x^2/5 - 7/10

def ratioTen : ℝ := (3*x^2-3)/2
def ratioEighteen : ℝ := x^4 - (7*x^2-3)/2

/-- Multiplication of weight ten with itself, projected onto weight ten. -/
def u : ℂ := (IsAlgClosed.exists_pow_nat_eq ((-ratioTen * invRoot : ℝ) : ℂ)
  (show 0 < 2 by decide)).choose

/-- Multiplication of weight ten with itself, projected onto weight eighteen. -/
def v : ℂ := (IsAlgClosed.exists_pow_nat_eq ((-ratioEighteen * invRoot : ℝ) : ℂ)
  (show 0 < 2 by decide)).choose

private theorem u_sq : u^2 = ((-ratioTen * invRoot : ℝ) : ℂ) :=
  (IsAlgClosed.exists_pow_nat_eq ((-ratioTen * invRoot : ℝ) : ℂ) (show 0 < 2 by decide)).choose_spec

private theorem v_sq : v^2 = ((-ratioEighteen * invRoot : ℝ) : ℂ) :=
  (IsAlgClosed.exists_pow_nat_eq ((-ratioEighteen * invRoot : ℝ) : ℂ) (show 0 < 2 by decide)).choose_spec

theorem vacuum_eq : (dim⁻¹ : ℝ) - (invRoot : ℂ) * (u^2 + v^2) = 1 := by
  have e : ratioTen + ratioEighteen = dim - 1 := by rw [ratioTen, ratioEighteen, dim, q11]; ring
  have r : invRoot^2 = dim⁻¹ := by rw [invRoot, inv_pow, Real.sq_sqrt dim_pos.le]
  rw [u_sq,v_sq]
  norm_cast
  linear_combination invRoot^2 * e + (dim-1) * r + mul_inv_cancel₀ dim_pos.ne'

theorem ten_eq : (1 - (centerTen : ℂ)) * u^2 - v^2 / 2 = -(invRoot : ℂ) := by
  have e : (1-centerTen) * ratioTen - ratioEighteen / 2 = 1 := by
    rw [centerTen,ratioTen,ratioEighteen]
    linear_combination (-1/2) * polynomial
  rw [u_sq,v_sq]
  norm_cast
  linear_combination -invRoot * e

theorem eighteen_eq : (1 - (centerEighteen : ℂ)) * v^2 - u^2 / 2 = -(invRoot : ℂ) := by
  have e : (1-centerEighteen) * ratioEighteen - ratioTen / 2 = 1 := by
    rw [centerEighteen,ratioTen,ratioEighteen]
    linear_combination (23/10 - 3*x^2/5) * polynomial
  rw [u_sq,v_sq]
  norm_cast
  linear_combination -invRoot * e

end CatLib.SlTwo.SU2.E8
