/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:52:09 +08:00
-/
module

public import CatLib.Models.NearGroupFour.Evaluation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! # Recovering the coefficients from the integral tables

The conjugates of the two odd cyclic parameters differ by the sign
of the real radical v. The formulas give the parameter ordering used
in the recoupling matrix, including the value −i/2 at label two.
-/

@[expose] public section
noncomputable section
namespace CatLib.NearGroupFour.Coeff

open Complex

def dimension : ℂ := 2 + 2 * (Real.sqrt 2 : ℂ)

theorem dimension_invDim (s : Shape) : dimension * value (arithmetic s).invDim = 4 := by
  have h : (Real.sqrt 2 : ℂ)^2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  rw [value_invDim]
  unfold dimension
  linear_combination 4 * h

theorem halfU_value (s : Shape) :
    value (arithmetic s).halfU = (Real.sqrt 2 : ℂ) * v := by
  norm_num [arithmetic,value,cyclotomic,base]
  left
  linear_combination xi_real

theorem u_value (s : Shape) : value (arithmetic s).u = 2 * value (arithmetic s).halfU := by
  norm_num [arithmetic,value,cyclotomic,base]
  ring

theorem halfU_sq (s : Shape) : value (arithmetic s).halfU ^ 2 = value (arithmetic s).invDim := by
  have h : (Real.sqrt 2 : ℂ)^2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  rw [halfU_value,mul_pow,h,v_sq,value_invDim]
  norm_num [square,cyclotomic,base]
  linear_combination xi_real

def oddCoefficient (sign : ℂ) : ℂ :=
  1 - I * ((Real.sqrt 2:ℂ) - 1) + sign * v * (1 + I * (1 + (Real.sqrt 2:ℂ)))

theorem cyclic_odd :
    value (scalar .cyclic 1) = oddCoefficient (-1) ∧
    value (scalar .cyclic 3) = oddCoefficient 1 := by
  have h : (1+I)*xi = I * (Real.sqrt 2:ℂ) := by
    linear_combination I * xi_real + xi * I_sq
  constructor <;> norm_num [scalar,value,cyclotomic,base,oddCoefficient]
  · linear_combination -(1+v) * h
  · linear_combination (v-1) * h

theorem cyclic_two : star (value (scalar .cyclic 2) / 4) = -I / 2 := by
  norm_num [scalar,value,cyclotomic,base]
  ring

theorem klein_values :
    value (scalar .klein 1) = -2 * xi ∧
    value (scalar .klein 2) = 2 * I * xi ∧
    value (scalar .klein 3) = 2 := by
  norm_num [scalar,value,cyclotomic,base]

end CatLib.NearGroupFour.Coeff
