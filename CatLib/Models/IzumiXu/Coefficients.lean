/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 01:42:06 +08:00
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic

/-! # Exact coefficients of the Izumi–Xu recoupling

For δ = (3 + √21)/2, put t = 3/δ and u = 3/√δ. The eight integer
coordinates are the square-free monomials in t, u and a cube root
of unity. This suffices even for the phases from Evans–Gannon,
since i√(1 + 1/δ) = u(3 + t)(1 + 2ω)/9.
-/

@[expose] public section
namespace CatLib.IzumiXu

abbrev Label := Fin 4

noncomputable def t : ℝ := (Real.sqrt 21 - 3)/2
theorem t_pos : 0 < t := by
  unfold t
  linarith [Real.lt_sqrt_of_sq_lt (by norm_num : (3:ℝ)^2 < 21)]

theorem t_square : t^2 = 3-3*t := by
  unfold t
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 21)]

noncomputable def omega : ℂ := (-1 + (Real.sqrt 3:ℂ) * Complex.I)/2

theorem omega_square : omega^2 = -1-omega := by
  have sq : (Real.sqrt 3:ℂ)^2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  unfold omega
  linear_combination (Complex.I^2 * sq + 3 * Complex.I_sq)/4

namespace Coeff
abbrev K := ℤ × ℤ
abbrev L := K × K
abbrev R := L × L

def prod (x y : K) : K :=
  (x.1*y.1+3*x.2*y.2,x.1*y.2+x.2*y.1-3*x.2*y.2)

def mul (x y : L) : L :=
  (prod x.1 y.1 + prod (0,3) (prod x.2 y.2),prod x.1 y.2 + prod x.2 y.1)

def raw (x y : R) : R :=
  (mul x.1 y.1 - mul x.2 y.2,mul x.1 y.2 + mul x.2 y.1 - mul x.2 y.2)

def times (x y : R) : R := if x = 0 ∨ y = 0 then 0 else raw x y

def conj (x : R) : R := (x.1 - x.2, -x.2)

def phase (x : R) : R := (-x.2,x.1-x.2)

def scale : R := (((18,0),0),0)

noncomputable def ground (x : K) : ℂ := x.1 + x.2 * (t:ℂ)
noncomputable def realPart (x : L) : ℂ := ground x.1 + ground x.2 * (Real.sqrt (3*t):ℂ)
noncomputable def value (x : R) : ℂ := realPart x.1 + realPart x.2 * omega

theorem ground_add (x y : K) : ground (x+y) = ground x + ground y := by
  simp [ground]; ring
theorem ground_sub (x y : K) : ground (x-y) = ground x - ground y := by
  simp [ground]; ring
theorem ground_prod (x y : K) : ground (prod x y) = ground x * ground y := by
  have eq : (t:ℂ)^2 = 3-3*(t:ℂ) := by exact_mod_cast t_square
  simp [ground,prod]
  linear_combination -(x.2:ℂ)*y.2 * eq

theorem realPart_add (x y : L) : realPart (x+y) = realPart x + realPart y := by
  simp [realPart,ground_add]; ring
theorem realPart_sub (x y : L) : realPart (x-y) = realPart x - realPart y := by
  simp [realPart,ground_sub]; ring

theorem realPart_mul (x y : L) : realPart (mul x y) = realPart x * realPart y := by
  have eq : (Real.sqrt (3*t):ℂ)^2 = 3*(t:ℂ) := by
    have := t_pos
    exact_mod_cast Real.sq_sqrt (by positivity : (0:ℝ) ≤ 3*t)
  simp only [realPart,mul,ground_add,ground_prod,show ground (0,3) = 3*(t:ℂ) by norm_num [ground]]
  linear_combination -ground x.2 * ground y.2 * eq

theorem value_add (x y : R) : value (x+y) = value x + value y := by
  simp [value,realPart_add]; ring

@[simp] theorem value_zero : value 0 = 0 := by simp [value,realPart,ground]
@[simp] theorem value_scale : value scale = 18 := by norm_num [scale,value,realPart,ground]

theorem value_times (x y : R) : value (times x y) = value x * value y := by
  unfold times
  split
  · next h => rcases h with rfl|rfl <;> simp
  simp only [value,raw,realPart_add,realPart_sub,realPart_mul]
  linear_combination -realPart x.2 * realPart y.2 * omega_square

def sum : ℕ → (ℕ → R) → R
  | 0, _ => 0
  | n+1, f => sum n f + f n

theorem value_sum (n : ℕ) (f : ℕ → R) : value (sum n f) = ∑ j : Fin n, value (f j) := by
  induction n with
  | zero => simp [sum]
  | succ n ih => rw [sum,value_add,ih,Fin.sum_univ_castSucc]; rfl

def sumLabels (f : Label → R) : R := f 0 + f 1 + f 2 + f 3

theorem value_sumLabels (f : Label → R) : value (sumLabels f) = ∑ i, value (f i) := by
  simp [sumLabels,value_add,Fin.sum_univ_four,add_assoc]

end Coeff
end CatLib.IzumiXu
