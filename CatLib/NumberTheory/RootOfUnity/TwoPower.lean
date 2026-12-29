/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:10:03 +08:00
-/
module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! # Primitive roots of two-power order -/

@[expose] public section

/-- A primitive root of two-power order is characterized by its half-power. -/
theorem IsPrimitiveRoot.two_pow_iff {K : Type*} [Field K] [CharZero K]
    {z : K} (n : ℕ) : IsPrimitiveRoot z (2 ^ (n+1)) ↔ z ^ (2^n) = -1 := by
  constructor
  · intro h
    have s := h.pow_of_dvd (p := 2^n) (by positivity) (by rw [pow_succ]; exact dvd_mul_right _ _)
    rw [pow_succ, Nat.mul_div_cancel_left _ (by positivity)] at s
    exact s.eq_neg_one_of_two_right
  · intro h
    rw [IsPrimitiveRoot.iff_orderOf]
    apply orderOf_eq_prime_pow
    · rw [h]
      norm_num
    · rw [pow_succ,pow_mul,h,neg_one_sq]
