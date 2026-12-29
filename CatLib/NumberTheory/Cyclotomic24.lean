/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 19:07:27 +08:00
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.LinearCombination

/-! # Real coordinates for the twenty-fourth cyclotomic field

The four integer coordinates represent sums of multiples of 1, √2, √3
and √6. The real subfield arithmetic is shared by the exceptional WZW
tables and the rank-five LPR model.
-/

@[expose] public section
namespace CatLib.Cyclotomic24
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

structure Quad where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving DecidableEq

namespace Quad

instance : Zero Quad := ⟨⟨0,0,0,0⟩⟩
instance : One Quad := ⟨⟨1,0,0,0⟩⟩
instance : Add Quad := ⟨fun x y => ⟨x.a+y.a, x.b+y.b, x.c+y.c, x.d+y.d⟩⟩
instance : Neg Quad := ⟨fun x => ⟨-x.a,-x.b,-x.c,-x.d⟩⟩
instance : Sub Quad := ⟨fun x y => x + -y⟩
instance : Mul Quad := ⟨fun x y =>
  ⟨x.a*y.a + 2*x.b*y.b + 3*x.c*y.c + 6*x.d*y.d,
   x.a*y.b + x.b*y.a + 3*(x.c*y.d + x.d*y.c),
   x.a*y.c + x.c*y.a + 2*(x.b*y.d + x.d*y.b),
   x.a*y.d + x.d*y.a + x.b*y.c + x.c*y.b⟩⟩
def scale (n : ℤ) (x : Quad) : Quad := ⟨x.a*n,x.b*n,x.c*n,x.d*n⟩
def flip (x : Quad) : Quad := ⟨x.a,x.b,-x.c,-x.d⟩
def adj (x : Quad) : Quad :=
  let z := x * flip x
  flip x * ⟨z.a,-z.b,0,0⟩

noncomputable def val (x : Quad) : ℂ :=
  x.a + x.b * Real.sqrt 2 + (x.c + x.d * Real.sqrt 2) * Real.sqrt 3

@[simp] theorem zero : val 0 = 0 := by change val ⟨0,0,0,0⟩ = 0; simp [val]
@[simp] theorem one : val 1 = 1 := by change val ⟨1,0,0,0⟩ = 1; simp [val]

@[simp] theorem add (x y : Quad) : val (x+y) = val x + val y := by
  change val ⟨_,_,_,_⟩ = _
  unfold val
  push_cast
  ring
@[simp] theorem neg (x : Quad) : val (-x) = -val x := by
  change val ⟨_,_,_,_⟩ = _
  unfold val
  push_cast
  ring
@[simp] theorem sub (x y : Quad) : val (x-y) = val x - val y := by
  rw [show x-y = x + -y from rfl, add, neg, sub_eq_add_neg]
@[simp] theorem scal (n : ℤ) (x : Quad) : val (scale n x) = n * val x := by
  unfold scale val
  push_cast
  ring

@[simp] theorem mul (x y : Quad) : val (x*y) = val x * val y := by
  have s₂ : (Real.sqrt 2 : ℂ)^2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have s₃ : (Real.sqrt 3 : ℂ)^2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  change val ⟨_,_,_,_⟩ = _
  unfold val
  push_cast
  ring_nf
  simp only [s₂,s₃]
  ring

end Quad

@[simp] theorem Quad.star_val (x : Quad) : star x.val = x.val := by
  simp [Quad.val, star_mul']

/-- Integral numerators with real and imaginary parts in the real basis. -/
abbrev Numerator := Quad × Quad

def times (v w : Numerator) : Numerator :=
  (v.1 * w.1 - v.2 * w.2, v.1 * w.2 + v.2 * w.1)

def conjugate (v : Numerator) : Numerator := (v.1, -v.2)

noncomputable def value (v : Numerator) : ℂ := v.1.val + v.2.val * Complex.I

@[simp] theorem value_zero : value 0 = 0 := by simp [value]

@[simp] theorem value_add (v w : Numerator) : value (v + w) = value v + value w := by
  simp only [value, Prod.fst_add, Prod.snd_add, Quad.add]
  ring

@[simp] theorem value_times (v w : Numerator) : value (times v w) = value v * value w := by
  simp only [value, times, Quad.add, Quad.sub, Quad.mul]
  linear_combination -v.2.val * w.2.val * Complex.I_sq

@[simp] theorem value_conjugate (v : Numerator) : value (conjugate v) = star (value v) := by
  simp [value, conjugate, star_mul']

end CatLib.Cyclotomic24
