/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:19:09 +08:00
-/
module

public import Mathlib.Algebra.Star.Basic
public import Mathlib.FieldTheory.Finite.Basic

/-! # The involution and norm of a finite quadratic field

Work directly with the given star structure. Cyclicity of the unit
group shows that the involution is nontrivial and every fixed scalar
is a norm. This argument includes characteristic two.
-/

public section
namespace CatLib.Unitary

variable {F : Type*} [Field F] [Finite F] [StarRing F] {Q : ℕ}
    (hq : 2 ≤ Q) (card : Nat.card F = Q ^ 2)
    (star_pow : ∀ x : F, star x = x ^ Q)

include hq card star_pow

/-- A quadratic Frobenius involution is nontrivial. -/
theorem exists_not_fixed : ∃ x : F, star x ≠ x := by
  have lt : Q - 1 < Nat.card Fˣ := by
    rw [Nat.card_units, card]
    have : Q < Q ^ 2 := by nlinarith
    omega
  obtain ⟨a, ne⟩ := exists_pow_ne_one_of_isCyclic (by omega : Q - 1 ≠ 0) lt
  refine ⟨a, fun h => ne ?_⟩
  rw [star_pow] at h
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Units.val_one]
  apply mul_right_cancel₀ a.ne_zero
  rw [← pow_succ, Nat.sub_add_cancel (by omega), h, one_mul]

/-- A nonidentity scalar of norm one. -/
theorem exists_nontrivial_norm_one : ∃ t : F, t ≠ 1 ∧ star t * t = 1 := by
  obtain ⟨a, ne⟩ := exists_not_fixed hq card star_pow
  have ha : a ≠ 0 := fun h => ne (by rw [h, star_zero])
  refine ⟨star a / a, mt (div_eq_one_iff_eq ha).mp ne, ?_⟩
  rw [star_div₀, star_star, div_mul_div_comm, mul_comm a, div_self
    (mul_ne_zero (star_ne_zero.mpr ha) ha)]

/-- The norm map onto the fixed scalars is surjective. -/
theorem exists_norm_eq {a : F} (fixed : star a = a) : ∃ t : F, star t * t = a := by
  by_cases zero : a = 0
  · exact ⟨0, by simp [zero]⟩
  let u := Units.mk0 a zero
  have pow : u ^ (Q - 1) = 1 := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    change a ^ (Q - 1) = 1
    apply mul_right_cancel₀ zero
    rw [← pow_succ, Nat.sub_add_cancel (by omega), ← star_pow, fixed, one_mul]
  obtain ⟨g, gen⟩ := IsCyclic.exists_monoid_generator (α := Fˣ)
  obtain ⟨n, h⟩ := gen u
  change g ^ n = u at h
  have ord : orderOf g = (Q + 1) * (Q - 1) := by
    rw [orderOf_eq_card_of_forall_mem_zpowers (fun t => mem_powers_iff_mem_zpowers.mp (gen t)),
      Nat.card_units, card]
    simpa using Nat.sq_sub_sq Q 1
  have d : Q + 1 ∣ n := by
    apply (mul_dvd_mul_iff_right (by omega : Q - 1 ≠ 0)).mp
    rw [← ord, orderOf_dvd_iff_pow_eq_one, pow_mul, h, pow]
  obtain ⟨m, rfl⟩ := d
  refine ⟨↑(g ^ m), ?_⟩
  rw [star_pow, ← pow_succ, ← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm m, h]
  rfl

end CatLib.Unitary
