/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:51:43 +08:00
-/
module

public import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.LinearCombination

/-! # Two roots of a reciprocal quadratic -/

@[expose] public section
namespace CatLib
variable {K : Type*} [Field K] {x y a : K}

/-- Two distinct roots of a monic quadratic with constant term one are inverses. -/
theorem reciprocal_roots (hx : x ^ 2 + a * x + 1 = 0) (hy : y ^ 2 + a * y + 1 = 0) :
    x = y ∨ x * y = 1 := by
  have h : (x-y)*(x*y-1) = 0 := by linear_combination y*hx - x*hy
  exact (mul_eq_zero.mp h).imp sub_eq_zero.mp sub_eq_zero.mp

/-- The trace of a reciprocal pair distinguishes it up to inversion. -/
theorem add_inv_eq_add_inv_iff (hx : x ≠ 0) (hy : y ≠ 0) :
    x + x⁻¹ = y + y⁻¹ ↔ x = y ∨ x = y⁻¹ := by
  constructor
  · intro e
    have px : x ^ 2 + (-(x+x⁻¹)) * x + 1 = 0 := by
      linear_combination -(inv_mul_cancel₀ hx)
    have py : y ^ 2 + (-(x+x⁻¹)) * y + 1 = 0 := by
      rw [e]
      linear_combination -(inv_mul_cancel₀ hy)
    exact (reciprocal_roots px py).imp_right eq_inv_of_mul_eq_one_left
  · rintro (rfl|rfl)
    · rfl
    · rw [inv_inv,add_comm]

end CatLib
