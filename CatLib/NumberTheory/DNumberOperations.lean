/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 14:47:50 +08:00
-/
module

public import CatLib.NumberTheory.DNumberField

/-! # Powers and integer factors of d-numbers -/

@[expose] public section
noncomputable section
namespace CatLib.IsDNumberIn
variable {L : Type*} [Field L] [CharZero L] {x : L}

theorem integral_ratio (hx : IsDNumberIn x) (σ : L ≃ₐ[ℚ] L) :
    IsIntegral ℤ (x / σ x) := by
  by_cases h : x = 0
  · rw [h, zero_div]; exact isIntegral_zero
  obtain ⟨_,e⟩ := hx
  obtain ⟨y,hy⟩ := Ideal.span_singleton_le_span_singleton.mp (e σ).le
  have eq : x = σ x * (y : L) := congrArg Subtype.val hy
  rw [show x / σ x = y from (div_eq_iff ((map_ne_zero σ).mpr h)).mpr
    (eq.trans (mul_comm _ _))]
  exact y.property

theorem pow (hx : IsDNumberIn x) (n : ℕ) : IsDNumberIn (x ^ n) := by
  apply isDNumberIn_of_integral_ratios (hx.choose.pow n)
  intro σ
  rw [map_pow, ← div_pow]
  exact (hx.integral_ratio σ).pow n

/-- Removing a nonzero integer factor preserves the d-number property
as soon as the quotient is known to be integral. -/
theorem of_nat_mul {n : ℕ} (hn : n ≠ 0) (hx : IsIntegral ℤ x)
    (h : IsDNumberIn ((n : L) * x)) : IsDNumberIn x := by
  apply isDNumberIn_of_integral_ratios hx
  intro σ
  have a := h.integral_ratio σ
  rwa [map_mul, map_natCast, mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hn)] at a

end CatLib.IsDNumberIn
