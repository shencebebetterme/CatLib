/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 20:56:38 +08:00
-/
module

public import CatLib.Models.SlTwo.RacahRecurrence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Symmetric factorial form of the Racah formula

The reflection identity `[v+1]! [k-v]! = [k+1]!` replaces the numerator
of the summand by a fourth reciprocal factorial. The four triangle factors
then combine into the product of all sixteen differences of upper and
lower bounds.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.Racah

/-- Quantum factorial of a signed index, using its nonnegative part. -/
def fac (k : ℕ) (n : ℤ) : ℝ := qFactorial k n.toNat

/-- Four quantum factorials from a single lower bound `a`. -/
def block (k : ℕ) (a e f g h : ℤ) : ℝ :=
  fac k (e-a) * fac k (f-a) * fac k (g-a) * fac k (h-a)

/-- The product `∏ᵢ ∏ⱼ [qⱼ−pᵢ]!` of all sixteen factorials. -/
def volume (k : ℕ) (a b c d e f g h : ℤ) : ℝ :=
  block k a e f g h * block k b e f g h * block k c e f g h * block k d e f g h

end CatLib.SlTwo.Racah
