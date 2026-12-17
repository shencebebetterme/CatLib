/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:44:55 +08:00
-/
module

public import Mathlib.FieldTheory.Finite.Basic
import CatLib.GroupTheory.PSL2Arithmetic
import CatLib.GroupTheory.PSLPrimeArithmetic
import Mathlib.Data.Nat.ModEq

/-! # The exceptional arithmetic for PSL(3,q)

If q + 1 has no odd prime divisor, the field order q must be prime.
Apart from q = 3 it is 1 modulo 3. Thus 3 divides q² + q + 1 while
every prime of order three for q is coprime to q − 1, giving the
strict bound required for the index of a solvable subgroup.
-/

public section

namespace CatLib.PSLPrime

/-- For an odd prime r we have r^(2m+1) ≡ r modulo 2(r+1).
Thus when q + 1 is a power of two, q + 1 and r + 1 are equal. -/
private theorem odd_power_eq_prime {q r m e : ℕ} (hr : r.Prime)
    (eq : q = r ^ (2 * m + 1)) (he : q + 1 = 2 ^ e) (four : 4 ∣ q + 1) :
    q = r := by
  have odd : Odd r := hr.odd_of_ne_two fun h => by
    have : 2 ∣ q := by rw [eq, h, pow_succ]; exact dvd_mul_left _ _
    omega
  have sq : 1 ≡ r ^ 2 [MOD 2 * (r + 1)] := by
    have := hr.two_le
    rw [Nat.modEq_iff_dvd' (by nlinarith : 1 ≤ r ^ 2),
      show r ^ 2 - 1 = (r + 1) * (r - 1) by simpa using Nat.sq_sub_sq r 1,
      mul_comm (r + 1)]
    exact mul_dvd_mul_right (show 2 ∣ r - 1 by obtain ⟨t, ht⟩ := odd; omega) _
  have mod : r + 1 ≡ q + 1 [MOD 2 * (r + 1)] := by
    simpa [eq, pow_succ, pow_mul] using ((sq.pow m).mul_right r).add_right 1
  have d : r + 1 ∣ 2 ^ e := by
    rw [← he, ← Nat.modEq_zero_iff_dvd]
    exact (mod.symm.of_dvd (dvd_mul_left _ _)).trans (Nat.modEq_zero_iff_dvd.mpr dvd_rfl)
  obtain ⟨i, le, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp d
  rcases le.eq_or_lt with h | h
  · rw [h] at hi
    omega
  have twice : 2 * (r + 1) ∣ q + 1 := by
    rw [he, hi, ← pow_succ']
    exact pow_dvd_pow 2 h
  have bad := Nat.modEq_zero_iff_dvd.mp (mod.trans (Nat.modEq_zero_iff_dvd.mpr twice))
  have := Nat.le_of_dvd (Nat.succ_pos r) bad
  omega

/-- A finite field with q + 1 a power of two is a prime field. -/
theorem prime_of_two_power_succ {F : Type*} [Field F] [Finite F]
    {e : ℕ} (he : Nat.card F + 1 = 2 ^ e) : (Nat.card F).Prime := by
  have hq : 1 < Nat.card F := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  have four : 4 ∣ Nat.card F + 1 := by
    have large : 2 ≤ e := by
      by_contra! small
      interval_cases e <;> norm_num at he <;> omega
    rw [he]
    exact pow_dvd_pow 2 large
  let := Fintype.ofFinite F
  obtain ⟨r, _, n, hr, eq⟩ := FiniteField.card' F
  rw [← Nat.card_eq_fintype_card] at eq
  rcases Nat.even_or_odd (n : ℕ) with ⟨m, hm⟩ | ⟨m, hm⟩
  · rw [hm, ← two_mul, mul_comm, pow_mul] at eq
    rw [eq] at four
    rcases Nat.even_or_odd (r ^ m) with ⟨t, ht⟩ | ⟨t, ht⟩
    · rw [ht, show (t + t) ^ 2 = 4 * t ^ 2 by ring] at four
      omega
    · rw [ht, show (2 * t + 1) ^ 2 = 4 * (t ^ 2 + t) + 1 by ring] at four
      omega
  · rw [hm] at eq
    rw [odd_power_eq_prime hr eq he four]
    exact hr

/-- At q ≡ 1 modulo 3 the full p-part for a prime of order three
divides the third cyclotomic value after removing a factor of 3. -/
theorem order_three_power_lt_sq {q p : ℕ} (hq : 2 ≤ q) (three : 3 ∣ q - 1)
    (hp : p.Prime) (ord : ∀ i : ℕ, p ∣ q ^ i - 1 ↔ 3 ∣ i)
    (n : ℕ) (div : p ^ n ∣ q ^ 3 - 1) : p ^ n < q ^ 2 := by
  have nd : ¬ p ∣ q - 1 := by simpa using (mt (ord 1).mp (by decide))
  have cop := (hp.coprime_iff_not_dvd.mpr nd).pow_left n
  have fac : q ^ 3 - 1 = (q - 1) * (q ^ 2 + q + 1) := by
    apply Nat.sub_eq_of_eq_add
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ q by omega)
    rw [Nat.add_sub_cancel_left]
    ring
  rw [fac, cop.dvd_mul_left] at div
  have fact : 3 ∣ q ^ 2 + q + 1 := by
    have h : 1 ≡ q [MOD 3] := (Nat.modEq_iff_dvd' (by omega)).mpr three
    exact Nat.modEq_zero_iff_dvd.mp
      ((((h.symm.pow 2).add h.symm).add_right 1).trans (by decide))
  have both := (cop.of_dvd_right three).mul_dvd_of_dvd_of_dvd div fact
  have le := Nat.le_of_dvd (by positivity) both
  nlinarith

/-- The prime used when q + 1 has no odd prime factor, with the
exceptional field of three elements separated out. -/
theorem exists_three_prime {F : Type*} [Field F] [Finite F]
    (none : ¬ ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ Nat.card F + 1) :
    Nat.card F = 3 ∨ ((Nat.card F).Prime ∧ ∃ p : ℕ, p.Prime ∧ ¬ p ∣ Nat.card F ∧
      (∀ i : ℕ, p ∣ Nat.card F ^ i - 1 ↔ 3 ∣ i) ∧
      ∀ n : ℕ, p ^ n ∣ Nat.card F ^ 3 - 1 → p ^ n < Nat.card F ^ 2) := by
  obtain ⟨e, he⟩ := (PSL2Prime.odd_prime_or_two_power (Nat.succ_ne_zero _)).resolve_left none
  have prime := prime_of_two_power_succ he
  by_cases h : Nat.card F = 3
  · exact Or.inl h
  have minus : ¬ 3 ∣ Nat.card F + 1 := fun d => none ⟨3, by decide, by decide, d⟩
  have nz : ¬ 3 ∣ Nat.card F := fun d => h ((prime.dvd_iff_eq (by decide : 3 ≠ 1)).mp d)
  have three : 3 ∣ Nat.card F - 1 := by omega
  obtain ⟨p, hp, nd, ord⟩ := exists_order_prime_of_odd prime.two_le
    (by decide : Nat.Prime 3) (by decide)
  exact Or.inr ⟨prime, p, hp, nd, ord, order_three_power_lt_sq prime.two_le three hp ord⟩

end CatLib.PSLPrime
