/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 17:01:16 +08:00
-/
module

public import Mathlib.Basic.Complex.Basic

/-! # Signs indexed by parity

The even sign preserves the argument and the odd sign negates it. The
scalar and unit conventions here are those of Ce Shen's work on
spherical covers and fermionic zesting.
-/

@[expose] public section
namespace CatLib.BoolSign

/-- Orient a generator by the sign of the given parity. -/
def oriented {A : Type*} [Neg A] (b : Bool) (x : A) : A := if b then -x else x

@[simp] theorem even {A : Type*} [Neg A] (x : A) : oriented false x = x := rfl
@[simp] theorem odd {A : Type*} [Neg A] (x : A) : oriented true x = -x := rfl

/-- The two values of the nontrivial character of a group of order two. -/
def signScalar (b : Bool) : ℂ := oriented b 1

/-- The same character with values in units. -/
def sign (b : Bool) : ℂˣ := oriented b 1

theorem sign_xor (a b : Bool) : sign (a ^^ b) = sign a * sign b := by
  cases a <;> cases b <;> simp [sign]

end CatLib.BoolSign
