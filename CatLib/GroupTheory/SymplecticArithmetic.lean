/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:56:51 +08:00
-/
module

public import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.Bertrand
import Mathlib.FieldTheory.Finite.Basic

/-! # A prime of order 2d for the symplectic group

For odd prime d, use the alternating geometric sum (qᵈ+1)/(q+1).
It exceeds d except when q=2 and d=3, and is never divisible by d².
This avoids a general primitive divisor theorem.
-/

public section
namespace CatLib.SymplecticPrime

open Finset
variable {q d p : ℕ}

private theorem large (hq : 2 ≤ q) (hd : 3 ≤ d) (exc : 2 < q ∨ 3 < d) :
    d * (q+1) < q^d + 1 := by
  induction d, hd using Nat.le_induction with
  | base =>
    have : 3 ≤ q := by omega
    nlinarith [Nat.mul_le_mul this (Nat.mul_le_mul this this)]
  | succ d hd ih =>
    by_cases h : 2 < q ∨ 3 < d
    · have lower := ih h
      have bound : q + 1 ≤ q^d := by nlinarith
      rw [pow_succ]
      nlinarith
    · have eq : q = 2 := by omega
      have d3 : d = 3 := by omega
      rw [eq, d3]
      decide

private theorem geom_pow {x : ℤ} (dvd : (p : ℤ) ∣ ∑ i ∈ range d, x^i) :
    (x : ZMod p)^d = 1 := by
  have sum := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr dvd
  rw [Int.cast_sum] at sum
  simp only [Int.cast_pow] at sum
  rw [← sub_eq_zero, ← geom_sum_mul, sum, zero_mul]

private theorem square_not_dvd (x : ℤ) (hd : d.Prime) (odd : Odd d) :
    ¬ (d : ℤ)^2 ∣ ∑ i ∈ range d, x^i := by
  have : Fact d.Prime := ⟨hd⟩
  intro square
  have div := (dvd_pow_self (d : ℤ) (by decide : 2 ≠ 0)).trans square
  have eq : (x : ZMod d) = 1 := (ZMod.pow_card _).symm.trans (geom_pow div)
  obtain ⟨b,hb⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub 1 x d).mp (by simpa using eq.symm)
  have h := odd_sq_dvd_geom_sum₂_sub (1 : ℤ) b odd
  rw [← eq_add_of_sub_eq' hb] at h
  simp only [one_pow, mul_one] at h
  have small : d ^ 2 ∣ d := by
    have h' := dvd_sub square h
    rw [sub_sub_cancel] at h'
    exact_mod_cast h'
  rw [pow_two, mul_dvd_left_iff_isUnit hd.ne_zero] at small
  exact hd.ne_one (Nat.isUnit_iff.mp small)

private theorem geom_prime (hq : 2 ≤ q) (hd : d.Prime) (odd : Odd d)
    (exc : 2 < q ∨ 3 < d) :
    ∃ p : ℕ, p.Prime ∧ p ≠ d ∧ (p : ℤ) ∣ ∑ i ∈ range d, (-(q : ℤ))^i := by
  let S := ∑ i ∈ range d, (-(q : ℤ))^i
  have eq : S * (q+1 : ℤ) = (q : ℤ)^d + 1 := by
    have e := geom_sum_mul (-(q : ℤ)) d
    rw [odd.neg_pow] at e
    unfold S
    linear_combination -e
  have hd3 := hd.two_le
  have ne := Nat.odd_iff.mp odd
  have lt : (d : ℤ) * (q+1) < (q : ℤ)^d + 1 := by
    exact_mod_cast large hq (by omega : 3 ≤ d) exc
  rw [← eq] at lt
  have low : (d : ℤ) < S := lt_of_mul_lt_mul_right lt (by positivity)
  let s := S.toNat
  have hs : (s : ℤ) = S := Int.toNat_of_nonneg (by omega)
  have high : d < s := by omega
  suffices ∃ p : ℕ, p.Prime ∧ p ≠ d ∧ p ∣ s by
    obtain ⟨p,hp,np,div⟩ := this
    refine ⟨p,hp,np,?_⟩
    change (p : ℤ) ∣ S
    rw [← hs]
    exact_mod_cast div
  by_cases h : d ∣ s
  · obtain ⟨m,hm⟩ := h
    obtain ⟨p,hp,div⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by
      intro e
      rw [e, mul_one] at hm
      omega)
    refine ⟨p,hp,?_,hm.symm ▸ dvd_mul_of_dvd_right div d⟩
    rintro rfl
    apply square_not_dvd (-(q : ℤ)) hd odd
    change (p : ℤ)^2 ∣ S
    rw [← hs]
    exact_mod_cast (show p^2 ∣ s by rw [hm, sq]; exact mul_dvd_mul_left _ div)
  obtain ⟨p,hp,div⟩ := Nat.exists_prime_and_dvd ((hd.one_lt.trans high).ne')
  exact ⟨p,hp,fun e => h (e ▸ div),div⟩

/-- A prime of exact multiplicative order 2d. -/
theorem twice_prime_order (hq : 2 ≤ q) (hd : d.Prime) (odd : Odd d)
    (exc : 2 < q ∨ 3 < d) :
    ∃ p : ℕ, p.Prime ∧ ¬ p ∣ q ∧ p ≠ 2 ∧
      (∀ i : ℕ, p ∣ q^i - 1 ↔ 2*d ∣ i) := by
  obtain ⟨p,hp,ne,div⟩ := geom_prime hq hd odd exc
  have : Fact p.Prime := ⟨hp⟩
  have : Fact d.Prime := ⟨hd⟩
  have pow : (-(q : ZMod p))^d = 1 := by simpa using geom_pow div
  have nz : ¬ p ∣ q := by
    intro h
    rw [(ZMod.natCast_eq_zero_iff _ p).mpr h, neg_zero, zero_pow hd.ne_zero] at pow
    exact zero_ne_one pow
  have not_one : -(q : ZMod p) ≠ 1 := by
    intro h
    have z := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr div
    simp [h] at z
    exact ne ((hd.dvd_iff_eq hp.ne_one).mp ((ZMod.natCast_eq_zero_iff _ p).mp z)).symm
  have o : orderOf (-(q : ZMod p)) = d := orderOf_eq_prime pow not_one
  have nt : p ≠ 2 := by
    rintro rfl
    have h := ZMod.pow_card (-(q : ZMod 2))
    rw [sq] at h
    exact not_one (mul_left_cancel₀ (neg_ne_zero.mpr (mt
      (ZMod.natCast_eq_zero_iff _ _).mp nz)) (h.trans (mul_one _).symm))
  have omin : orderOf (-1 : ZMod p) = 2 := by
    rw [orderOf_neg_one, ringChar.eq (ZMod p) p, ite_eq_right nt]
  have ord : orderOf (q : ZMod p) = 2*d := by
    have cop : (orderOf (-1 : ZMod p)).Coprime (orderOf (-(q : ZMod p))) := by
      rw [omin, o]
      exact Nat.prime_two.coprime_iff_not_dvd.mpr (by have := Nat.odd_iff.mp odd; omega)
    simpa [omin, o] using
      (Commute.all (-1 : ZMod p) (-(q : ZMod p))).orderOf_mul_eq_mul_orderOf_of_coprime cop
  refine ⟨p,hp,nz,nt,fun i => ?_⟩
  rw [← ord, orderOf_dvd_iff_pow_eq_one, ← ZMod.natCast_eq_zero_iff,
    Nat.cast_sub (one_le_pow₀ (by omega : 1 ≤ q)), Nat.cast_one, Nat.cast_pow, sub_eq_zero]

/-- Choose the extension degree for the SL₂ subgroup. -/
theorem choose_degree {n : ℕ} (hn : 3 ≤ n) (hq : 2 ≤ q) (exc : 2 < q ∨ 5 ≤ n) :
    ∃ d p : ℕ, 3 ≤ d ∧ Odd d ∧ d ≤ n ∧ n < 2*d ∧ p.Prime ∧ ¬ p ∣ q ∧ p ≠ 2 ∧
      (∀ i : ℕ, p ∣ q^i - 1 ↔ 2*d ∣ i) := by
  obtain ⟨d,hd,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul ((n+1)/2) (by omega)
  have odd := hd.odd_of_ne_two (by omega)
  have hm := Nat.odd_iff.mp odd
  obtain ⟨p,hp,cop,nt,ord⟩ := twice_prime_order hq hd odd (by omega)
  exact ⟨d,p,by omega,odd,by omega,by omega,hp,cop,nt,ord⟩

end CatLib.SymplecticPrime
