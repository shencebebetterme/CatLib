/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-23 01:42:06 +08:00
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic

/-! # Exact coefficients of the two nonintegral near-group models on C₃

For multiplicity m = 3 or 6 and positive dimension δ, put t = 3/δ
and u = 3/√δ. Then t² = 3 − mt and u² = 3t. Eight integral coordinates
in the square-free monomials in t, u and a cube root of unity suffice
with a common denominator of 72. In the multiplicity-six solution,
√3 = (t+3)/2 and i/√(8√3) = (1+2ω)u(t+9)/72.
-/

@[expose] public section
namespace CatLib.IzumiXu

abbrev Label := Fin 4

/-- Cases with one or two copies of each C₃ character in the triple channel. -/
inductive Branch where
  | three
  | six
  deriving DecidableEq

def Branch.mult : Branch → ℕ
  | .three => 3
  | .six => 6

instance (s : Branch) : NeZero s.mult := by cases s <;> constructor <;> decide

noncomputable def t : Branch → ℝ
  | .three => (Real.sqrt 21 - 3)/2
  | .six => 2*Real.sqrt 3-3

theorem t_pos (s : Branch) : 0 < t s := by
  cases s <;> norm_num [t]
  · linarith [Real.lt_sqrt_of_sq_lt (by norm_num : (3:ℝ)^2 < 21)]
  · linarith [Real.lt_sqrt_of_sq_lt (by norm_num : (3/2:ℝ)^2 < 3)]

theorem t_square (s : Branch) : (t s)^2 = 3-s.mult*t s := by
  cases s <;> norm_num [t,Branch.mult]
  · nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 21)]
  · nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

noncomputable def omega : ℂ := (-1 + (Real.sqrt 3:ℂ) * Complex.I)/2

theorem omega_square : omega^2 = -1-omega := by
  have sq : (Real.sqrt 3:ℂ)^2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  unfold omega
  linear_combination (Complex.I^2 * sq + 3 * Complex.I_sq)/4

namespace Coeff
abbrev K := ℤ × ℤ
abbrev L := K × K
abbrev R := L × L

variable (s : Branch)

def prod (x y : K) : K :=
  (x.1*y.1+3*x.2*y.2,x.1*y.2+x.2*y.1-s.mult*x.2*y.2)

def mul (x y : L) : L :=
  (prod s x.1 y.1 + prod s (0,3) (prod s x.2 y.2),prod s x.1 y.2 + prod s x.2 y.1)

def raw (x y : R) : R :=
  (mul s x.1 y.1 - mul s x.2 y.2,mul s x.1 y.2 + mul s x.2 y.1 - mul s x.2 y.2)

/- Evaluating coordinates before distributing a product lets the kernel
reuse equal scalar products from different paths in the pentagon. -/
def canonicalNat {α : Type} (n : ℕ) (f : ℕ → α) := match n with
  | 0 => f 0
  | i+1 => f (i+1)

def canonicalInt {α : Type} (n : ℤ) (f : ℤ → α) := match n with
  | .ofNat n => canonicalNat n fun x => f (.ofNat x)
  | .negSucc n => canonicalNat n fun x => f (.negSucc x)

def withK {α : Type} (x : K) (f : K → α) := canonicalInt x.1 fun a => canonicalInt x.2 fun b => f (a,b)
def withL {α : Type} (x : L) (f : L → α) := withK x.1 fun a => withK x.2 fun b => f (a,b)
def withR {α : Type} (x : R) (f : R → α) := withL x.1 fun a => withL x.2 fun b => f (a,b)

theorem withR_apply {α : Type} (x : R) (f : R → α) : withR x f = f x := by
  have hn (n : ℕ) (g : ℕ → α) : canonicalNat n g = g n := by cases n <;> rfl
  have hi (n : ℤ) (g : ℤ → α) : canonicalInt n g = g n := by
    cases n <;> simp [canonicalInt,hn]
  simp only [withR,withL,withK,hi]

def times (x y : R) : R :=
  if x = 0 ∨ y = 0 then 0 else withR x fun a => withR y fun b => raw s a b

def conj (x : R) : R := (x.1 - x.2, -x.2)

def phase (x : R) : R := (-x.2,x.1-x.2)

def scale : R := (((72,0),0),0)

noncomputable def ground (x : K) : ℂ := x.1 + x.2 * (t s:ℂ)
noncomputable def realPart (x : L) : ℂ := ground s x.1 + ground s x.2 * (Real.sqrt (3*t s):ℂ)
noncomputable def value (x : R) : ℂ := realPart s x.1 + realPart s x.2 * omega

theorem ground_add (x y : K) : ground s (x+y) = ground s x + ground s y := by
  simp [ground]; ring
theorem ground_sub (x y : K) : ground s (x-y) = ground s x - ground s y := by
  simp [ground]; ring
theorem ground_prod (x y : K) : ground s (prod s x y) = ground s x * ground s y := by
  have eq : (t s:ℂ)^2 = 3-(s.mult:ℂ)*(t s:ℂ) := by exact_mod_cast t_square s
  simp [ground,prod]
  linear_combination -(x.2:ℂ)*y.2 * eq

theorem realPart_add (x y : L) : realPart s (x+y) = realPart s x + realPart s y := by
  simp [realPart,ground_add]; ring
theorem realPart_sub (x y : L) : realPart s (x-y) = realPart s x - realPart s y := by
  simp [realPart,ground_sub]; ring

theorem realPart_mul (x y : L) : realPart s (mul s x y) = realPart s x * realPart s y := by
  have eq : (Real.sqrt (3*t s):ℂ)^2 = 3*(t s:ℂ) := by
    have := t_pos s
    exact_mod_cast Real.sq_sqrt (by positivity : (0:ℝ) ≤ 3*t s)
  simp only [realPart,mul,ground_add,ground_prod,show ground s (0,3) = 3*(t s:ℂ) by norm_num [ground]]
  linear_combination -ground s x.2 * ground s y.2 * eq

theorem value_add (x y : R) : value s (x+y) = value s x + value s y := by
  simp [value,realPart_add]; ring

@[simp] theorem value_zero : value s 0 = 0 := by simp [value,realPart,ground]
@[simp] theorem value_scale : value s scale = 72 := by norm_num [scale,value,realPart,ground]

theorem value_times (x y : R) : value s (times s x y) = value s x * value s y := by
  unfold times
  split
  · next h => rcases h with rfl|rfl <;> simp
  simp only [withR_apply,value,raw,realPart_add,realPart_sub,realPart_mul]
  linear_combination -realPart s x.2 * realPart s y.2 * omega_square

end Coeff
end CatLib.IzumiXu
