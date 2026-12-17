/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:37:12 +08:00
-/
module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Multiplicity
import Mathlib.FieldTheory.Finite.Basic

/-! # Primes of large multiplicative order for projective special linear groups

For rank parameter n ≥ 4, Bertrand's postulate supplies an odd prime d
strictly between n/2 and n. A prime divisor of the d-term geometric sum
other than d has the desired order d. The square of d cannot divide this
sum, so such a prime exists without the full Zsigmondy theorem.
-/

public section

namespace CatLib.PSLPrime

open Finset

variable {q p d : ℕ}

private theorem geom_pow_eq_one (dvd : p ∣ ∑ i ∈ range d, q ^ i) :
    (q : ZMod p) ^ d = 1 := by
  have sum := (ZMod.natCast_eq_zero_iff _ p).mpr dvd
  rw [Nat.cast_sum] at sum
  simp only [Nat.cast_pow] at sum
  rw [← sub_eq_zero, ← geom_sum_mul, sum, zero_mul]

/-- A prime divisor of the geometric sum, different from its prime
length d, gives a residue of exact order d. -/
theorem order_prime_of_dvd_geom_sum (hq : 2 ≤ q) (hd : d.Prime)
    (hp : p.Prime) (ne : p ≠ d) (dvd : p ∣ ∑ i ∈ range d, q ^ i) :
    ¬ p ∣ q ∧ (∀ i : ℕ, p ∣ q ^ i - 1 ↔ d ∣ i) := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact d.Prime := ⟨hd⟩
  have pow := geom_pow_eq_one dvd
  have not_one : (q : ZMod p) ≠ 1 := by
    intro h
    have z := (ZMod.natCast_eq_zero_iff _ p).mpr dvd
    simp [h] at z
    exact ne ((hd.dvd_iff_eq hp.ne_one).mp ((ZMod.natCast_eq_zero_iff _ p).mp z)).symm
  have ord : orderOf (q : ZMod p) = d := orderOf_eq_prime pow not_one
  constructor
  · intro h
    rw [(ZMod.natCast_eq_zero_iff _ p).mpr h, zero_pow hd.ne_zero] at pow
    exact zero_ne_one pow
  · intro i
    rw [← ord, orderOf_dvd_iff_pow_eq_one, ← ZMod.natCast_eq_zero_iff,
      Nat.cast_sub (one_le_pow₀ (by omega : 1 ≤ q)), Nat.cast_one, Nat.cast_pow,
      sub_eq_zero]

/-- In rank parameter three it suffices to have an odd prime dividing q + 1. -/
theorem exists_order_prime_three (hq : 2 ≤ q) (hp : p.Prime) (odd : p ≠ 2)
    (dvd : p ∣ q + 1) :
    ¬ p ∣ q ∧ (∀ i : ℕ, p ∣ q ^ i - 1 ↔ 2 ∣ i) :=
  order_prime_of_dvd_geom_sum hq Nat.prime_two hp odd (by simpa [geom_sum_two] using dvd)

private theorem square_not_dvd_geom_sum (hd : d.Prime) (odd : Odd d) :
    ¬ d ^ 2 ∣ ∑ i ∈ range d, q ^ i := by
  have : Fact d.Prime := ⟨hd⟩
  intro square
  have div := (dvd_pow_self d (by decide : 2 ≠ 0)).trans square
  have eq : (q : ZMod d) = 1 := (ZMod.pow_card _).symm.trans (geom_pow_eq_one div)
  have mod : (1 : ℕ) ≡ q [MOD d] := (ZMod.natCast_eq_natCast_iff _ _ _).mp
    (by simpa using eq.symm)
  obtain ⟨b, hb⟩ := mod.dvd
  rw [Nat.cast_one] at hb
  have h := odd_sq_dvd_geom_sum₂_sub (1 : ℤ) b odd
  rw [← eq_add_of_sub_eq' hb] at h
  simp only [one_pow, mul_one] at h
  have sq : (d : ℤ) ^ 2 ∣ ∑ i ∈ range d, (q : ℤ) ^ i := by exact_mod_cast square
  have small : d ^ 2 ∣ d := by
    have h' := dvd_sub sq h
    rw [sub_sub_cancel] at h'
    exact_mod_cast h'
  rw [pow_two, mul_dvd_left_iff_isUnit hd.ne_zero] at small
  exact hd.ne_one (Nat.isUnit_iff.mp small)

/-- Every odd prime d occurs as the order of q modulo some prime. -/
theorem exists_order_prime_of_odd (hq : 2 ≤ q) (hd : d.Prime) (odd : Odd d) :
    ∃ p : ℕ, p.Prime ∧ ¬ p ∣ q ∧ (∀ i : ℕ, p ∣ q ^ i - 1 ↔ d ∣ i) := by
  let s := ∑ i ∈ range d, q ^ i
  have large : d < s := by
    calc
      d = ∑ _i ∈ range d, (1 : ℕ) := by simp
      _ < s := sum_lt_sum (fun i _ => one_le_pow₀ (by omega : 1 ≤ q))
        ⟨1, mem_range.mpr hd.one_lt, by simpa using (show 1 < q from hq)⟩
  suffices ∃ p : ℕ, p.Prime ∧ p ≠ d ∧ p ∣ s by
    obtain ⟨p, hp, ne, dvd⟩ := this
    exact ⟨p, hp, order_prime_of_dvd_geom_sum hq hd hp ne dvd⟩
  by_cases h : d ∣ s
  · obtain ⟨m, hm⟩ := h
    obtain ⟨p, hp, dvd⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 from by
      rintro rfl
      rw [mul_one] at hm
      exact large.ne hm.symm)
    refine ⟨p, hp, ?_, hm.symm ▸ dvd_mul_of_dvd_right dvd d⟩
    rintro rfl
    apply square_not_dvd_geom_sum hd odd (q := q)
    change p ^ 2 ∣ s
    rw [hm, pow_two]
    exact mul_dvd_mul_left _ dvd
  · obtain ⟨p, hp, dvd⟩ := Nat.exists_prime_and_dvd ((hd.one_lt.trans large).ne')
    exact ⟨p, hp, fun e => h (e ▸ dvd), dvd⟩

/-- The arithmetic choice of order and prime for PSL(n,q), n ≥ 4. -/
theorem exists_order_prime {n q : ℕ} (hn : 4 ≤ n) (hq : 2 ≤ q) :
    ∃ d p : ℕ, 1 < d ∧ d < n ∧ n < 2 * d ∧ p.Prime ∧ ¬ p ∣ q ∧
      (∀ i : ℕ, p ∣ q ^ i - 1 ↔ d ∣ i) := by
  obtain ⟨d, hd, lo, hi⟩ := Nat.exists_prime_lt_and_le_two_mul (n / 2) (by omega)
  have odd := hd.odd_of_ne_two (by omega)
  obtain ⟨p, hp⟩ := exists_order_prime_of_odd hq hd odd
  obtain ⟨m, hm⟩ := odd
  exact ⟨d, p, hd.one_lt, by omega, by omega, hp⟩

end CatLib.PSLPrime
