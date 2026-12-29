/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:37:52 +08:00
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith

/-! # The coefficient ring for the 2D2 associator

Write `t = φ - 1`, so `t² = 1 - t` and the reciprocal of the noninvertible
dimension is `t³`. In the real gauge of Izumi, arXiv:1609.07604, §9,
twice each matrix coefficient is in ℤ[t, √t]. We evaluate exact integer
coordinates on 1, t, √t, t√t in ℂ.
-/

@[expose] public section
namespace CatLib.TwoDTwo.Coeff

noncomputable def t : ℝ := Real.goldenRatio - 1

theorem t_pos : 0 < t := sub_pos.mpr Real.one_lt_goldenRatio

theorem t_sq : t ^ 2 = 1 - t := by
  unfold t
  linarith [Real.goldenRatio_sq]

theorem t_cube : t ^ 3 = Real.sqrt 5 - 2 := by
  calc
    _ = 2 * t - 1 := by linear_combination (t - 1) * t_sq
    _ = _ := by unfold t Real.goldenRatio; ring

abbrev K := ℤ × ℤ
abbrev R := K × K

def scale : R := ((2, 0), 0)

def mul (x y : K) : K :=
  (x.1 * y.1 + x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

def shift (x : K) : K := (x.2, x.1 - x.2)

/-- The vanishing cases skip the remaining factors of a sparse path. -/
def times (x y : R) : R :=
  if x = 0 ∨ y = 0 then 0 else
    (mul x.1 y.1 + shift (mul x.2 y.2), mul x.1 y.2 + mul x.2 y.1)

noncomputable def ground (x : K) : ℂ := x.1 + x.2 * (t : ℂ)
noncomputable def value (x : R) : ℂ := ground x.1 + ground x.2 * (Real.sqrt t : ℂ)

theorem ground_add (x y : K) : ground (x + y) = ground x + ground y := by
  simp [ground]
  ring

theorem ground_mul (x y : K) : ground (mul x y) = ground x * ground y := by
  have e : (t : ℂ) ^ 2 = 1 - (t : ℂ) := by exact_mod_cast t_sq
  simp [mul, ground]
  linear_combination -(x.2 : ℂ) * y.2 * e

theorem ground_shift (x : K) : ground (shift x) = (t : ℂ) * ground x := by
  have e : (t : ℂ) ^ 2 = 1 - (t : ℂ) := by exact_mod_cast t_sq
  simp [shift, ground]
  linear_combination -(x.2 : ℂ) * e

@[simp] theorem value_zero : value 0 = 0 := by simp [value, ground]

@[simp] theorem value_scale : value scale = 2 := by norm_num [value, ground, scale]

theorem value_add (x y : R) : value (x + y) = value x + value y := by
  simp [value, ground_add]
  ring

theorem value_times (x y : R) : value (times x y) = value x * value y := by
  unfold times
  split
  · next h => rcases h with rfl | rfl <;> simp
  have e : (Real.sqrt t : ℂ) ^ 2 = t := by exact_mod_cast Real.sq_sqrt t_pos.le
  simp only [value, ground_add, ground_shift, ground_mul]
  linear_combination -ground x.2 * ground y.2 * e

end CatLib.TwoDTwo.Coeff
