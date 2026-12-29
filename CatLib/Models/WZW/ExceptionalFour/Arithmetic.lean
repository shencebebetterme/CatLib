/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 19:07:27 +08:00
-/
module

public import CatLib.NumberTheory.Cyclotomic24
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-! # Rational complex coordinates for the exceptional WZW tables

Extend the shared real coordinates with an imaginary part and a
positive integer denominator.
-/

@[expose] public section
namespace CatLib.WZW.ExceptionalFour
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

export Cyclotomic24 (Quad)
namespace Quad
export CatLib.Cyclotomic24.Quad (mk rec a b c d val add mul scal neg sub zero one adj flip scale)
end Quad

structure Coef where
  re : Quad
  im : Quad
  den : ℕ
  pos : 0 < den

namespace Coef

def make (x y : Quad) (n : ℕ) : Coef := ⟨x,y,n+1,Nat.succ_pos _⟩
def real (a b c d : ℤ) (n : ℕ := 1) : Coef := make ⟨a,b,c,d⟩ 0 (n-1)
instance : Zero Coef := ⟨make 0 0 0⟩
instance : One Coef := ⟨make 1 0 0⟩
instance : Add Coef := ⟨fun x y =>
  ⟨x.re.scale y.den + y.re.scale x.den, x.im.scale y.den + y.im.scale x.den,
    x.den*y.den, Nat.mul_pos x.pos y.pos⟩⟩
instance : Neg Coef := ⟨fun x => ⟨-x.re,-x.im,x.den,x.pos⟩⟩
instance : Sub Coef := ⟨fun x y => x + -y⟩
instance : Mul Coef := ⟨fun x y => ⟨x.re*y.re - x.im*y.im, x.re*y.im + x.im*y.re,
    x.den*y.den, Nat.mul_pos x.pos y.pos⟩⟩

noncomputable def val (x : Coef) : ℂ := (x.re.val + x.im.val * Complex.I) / x.den

theorem den_ne (x : Coef) : (x.den : ℂ) ≠ 0 := by exact_mod_cast x.pos.ne'

@[simp] theorem zero : val 0 = 0 := by change val (make 0 0 0) = 0; simp [make,val]
@[simp] theorem one : val 1 = 1 := by change val (make 1 0 0) = 1; simp [make,val]
@[simp] theorem add (x y : Coef) : val (x+y) = val x + val y := by
  change val ⟨_,_,_,_⟩ = _
  simp only [val,Quad.add,Quad.scal,Int.cast_natCast,Nat.cast_mul]
  have := den_ne x
  have := den_ne y
  field_simp
  ring
@[simp] theorem neg (x : Coef) : val (-x) = -val x := by
  change val ⟨_,_,_,_⟩ = _
  simp only [val,Quad.neg]
  ring
@[simp] theorem sub (x y : Coef) : val (x-y) = val x - val y := by
  rw [show x-y = x + -y from rfl, add, neg, sub_eq_add_neg]
@[simp] theorem mul (x y : Coef) : val (x*y) = val x * val y := by
  change val ⟨_,_,_,_⟩ = _
  simp only [val,Nat.cast_mul,div_mul_div_comm]
  congr 1
  exact Cyclotomic24.value_times (x.re, x.im) (y.re, y.im)

def vanishes (x : Coef) : Bool := decide (x.re = 0 ∧ x.im = 0)
theorem of_vanishes {x : Coef} (h : x.vanishes = true) : x.val = 0 := by
  obtain ⟨a,b⟩ := of_decide_eq_true h
  simp [val,a,b]

theorem eq {x y : Coef} (h : (x-y).vanishes = true) : x.val = y.val :=
  sub_eq_zero.mp ((sub x y).symm.trans (of_vanishes h))

end Coef
end CatLib.WZW.ExceptionalFour
