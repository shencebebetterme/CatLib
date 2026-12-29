/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:50:01 +08:00
-/
module

public import CatLib.Models.NearGroupFour.Phase
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! # Complex evaluation of the near-group coefficients of order four

The three quadratic relations suffice for multiplication. Conjugation
fixes the last generator v and sends the eighth root ξ to −iξ.
Consequently the same integer computations give both the inverse and
the adjoint of each recoupling matrix.
-/

@[expose] public section
noncomputable section
namespace CatLib.NearGroupFour.Coeff

open Complex
set_option maxHeartbeats 650000

def xi : ℂ := (1+I) * (Real.sqrt 2 : ℂ) / 2

def v : ℂ := (Real.sqrt (Real.sqrt 2 - 1) : ℂ)

def base (x : K) : ℂ := x.1 + x.2 * I

def cyclotomic (x : L) : ℂ := base x.1 + base x.2 * xi

def value (x : R) : ℂ := cyclotomic x.1 + cyclotomic x.2 * v

theorem xi_sq : xi ^ 2 = I := by
  have h : (Real.sqrt 2 : ℂ)^2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  unfold xi
  linear_combination ((1+I)^2 * h + 2 * I_sq)/4

theorem xi_real : (1-I)*xi = (Real.sqrt 2 : ℂ) := by
  unfold xi
  linear_combination -(Real.sqrt 2 : ℂ) * I_sq / 2

theorem sqrt_two_gt : (1:ℝ) < Real.sqrt 2 :=
  Real.lt_sqrt_of_sq_lt (by norm_num : (1:ℝ)^2 < 2)

theorem v_sq : v ^ 2 = cyclotomic square := by
  have h : v ^ 2 = (Real.sqrt 2:ℂ) - 1 := by
    unfold v
    exact_mod_cast Real.sq_sqrt (sub_nonneg.mpr sqrt_two_gt.le)
  rw [h]
  norm_num [cyclotomic,square,base]
  linear_combination -xi_real

theorem base_add (x y : K) : base (x + y) = base x + base y := by
  simp [base]
  ring

theorem base_quarter (x : K) : base (quarter x) = I * base x := by
  simp [base,quarter]
  linear_combination -(x.2 : ℂ) * I_sq

theorem base_gaussian (x y : K) : base (gaussian x y) = base x * base y := by
  simp [base,gaussian]
  linear_combination -(x.2 : ℂ) * y.2 * I_sq

theorem cyclotomic_add (x y : L) : cyclotomic (x + y) = cyclotomic x + cyclotomic y := by
  simp [cyclotomic,base_add]
  ring

theorem cyclotomic_prod (x y : L) : cyclotomic (prod x y) = cyclotomic x * cyclotomic y := by
  simp only [cyclotomic,prod,base_add,base_quarter,base_gaussian]
  linear_combination -base x.2 * base y.2 * xi_sq

theorem value_add (x y : R) : value (x + y) = value x + value y := by
  simp [value,cyclotomic_add]
  ring

theorem value_times (x y : R) : value (times x y) = value x * value y := by
  rw [times_raw]
  simp only [value,raw,cyclotomic_add,cyclotomic_prod]
  linear_combination -cyclotomic x.2 * cyclotomic y.2 * v_sq

theorem star_xi : star xi = -I * xi := by
  simp [xi,star_mul']
  linear_combination (Real.sqrt 2 : ℂ) * I_sq / 2

theorem star_cyclotomic (x : L) : star (cyclotomic x) = cyclotomic (bar x) := by
  rw [cyclotomic,star_add,star_mul',star_xi]
  simp [cyclotomic,bar,base]
  linear_combination (x.2.2:ℂ) * xi * I_sq

variable (s : Shape)

theorem star_value (x : R) : star (value x) = value ((arithmetic s).conj x) := by
  change star (value x) = value (conj x)
  simp [value,conj,star_mul',star_cyclotomic,v]

theorem value_invDim : value (arithmetic s).invDim = 2 * ((Real.sqrt 2:ℂ) - 1) := by
  norm_num [arithmetic,invDim,value,cyclotomic,base]
  linear_combination 2 * xi_real

theorem invDim_ne : value (arithmetic s).invDim ≠ 0 := by
  rw [value_invDim]
  exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr (by exact_mod_cast sqrt_two_gt.ne'))

theorem evaluation : ((arithmetic s).symbols s).Evaluation value 4 where
  zero := by simp [value,cyclotomic,base]
  add := value_add
  mul := value_times
  scale := by norm_num [Arithmetic.symbols,arithmetic,value,cyclotomic,base]
  ne := by norm_num

end CatLib.NearGroupFour.Coeff
