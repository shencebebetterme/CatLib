/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:20:04 +08:00
-/
module

public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.ModEq

/-! # Finite field orders with no odd prime dividing q−1

If q ≥ 4 then q is prime or q = 9 in this case, and q+1 has an odd
prime divisor. This is the exceptional arithmetic in the split torus test.
-/

public section
namespace CatLib.PSL2Prime

theorem odd_prime_or_two_power {m : ℕ} (pos : m ≠ 0) :
    (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ m) ∨ ∃ e : ℕ, m = 2 ^ e := by
  by_cases h : ∀ {d : ℕ}, d.Prime → d ∣ m → d = 2
  · exact Or.inr ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd pos h⟩
  push Not at h
  obtain ⟨p,hp,d,odd⟩ := h
  exact Or.inl ⟨p,hp,odd,d⟩

private theorem four_dvd {m e : ℕ} (h : m = 2 ^ e) (lt : 2 < m) : 4 ∣ m := by
  have he : 2 ≤ e := by
    by_contra! small
    interval_cases e <;> simp_all
  exact h.symm ▸ pow_dvd_pow 2 he

/-- If both neighbors of an integer t ≥ 2 are powers of two, t = 3. -/
theorem neighbors {t i j : ℕ} (ht : 2 ≤ t) (lo : t-1 = 2^i) (hi : t+1 = 2^j) :
    t = 3 := by
  have upper := four_dvd hi (by omega)
  by_contra h
  have lower := four_dvd lo (by omega)
  omega

private theorem square_field_order {q t e : ℕ} (hq : 4 ≤ q) (sq : q = t^2)
    (he : q-1 = 2^e) : q = 9 := by
  have ht : 2 ≤ t := by
    by_contra! small
    interval_cases t <;> simp_all
  have fac : (t+1)*(t-1) = 2^e := by
    rw [← he, sq]
    simpa using (Nat.sq_sub_sq t 1).symm
  obtain ⟨i,_,hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (show t-1 ∣ 2^e by rw [← fac]; exact dvd_mul_left _ _)
  obtain ⟨j,_,hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (show t+1 ∣ 2^e by rw [← fac]; exact dvd_mul_right _ _)
  rw [sq, neighbors ht hi hj]
  decide

/-- If q = rⁿ with n odd then q ≡ r mod 2(r−1). Since q−1 is a power
of two, this forces q−1 = r−1. -/
private theorem odd_field_order {q r n e : ℕ} (hq : 4 ≤ q) (hr : r.Prime)
    (eq : q = r^(2*n+1)) (he : q-1 = 2^e) : q = r := by
  have hh := four_dvd he (by omega)
  have hr2 : r ≠ 2 := by
    intro h
    have : 2 ∣ q := by rw [eq, h, pow_succ]; exact dvd_mul_left _ _
    omega
  have odd := hr.eq_two_or_odd.resolve_left hr2
  have low := hr.two_le
  have sq : 1 ≡ r^2 [MOD 2*(r-1)] := by
    rw [Nat.modEq_iff_dvd' (by nlinarith : 1 ≤ r^2),
      show r^2 - 1 = (r+1)*(r-1) by simpa using Nat.sq_sub_sq r 1]
    exact mul_dvd_mul_right (show 2 ∣ r+1 by omega) _
  have mod : r ≡ q [MOD 2*(r-1)] := by
    simpa [eq, pow_succ, pow_mul] using (sq.pow n).mul_right r
  have d : r-1 ∣ 2^e := by
    rw [← he]
    exact (Nat.modEq_iff_dvd' (show 1 ≤ q by omega)).mp (by
      have u : 1 ≡ r [MOD r-1] := (Nat.modEq_iff_dvd' (by omega)).mpr dvd_rfl
      simpa [eq] using u.pow (2*n+1))
  obtain ⟨i,le,hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp d
  rcases le.eq_or_lt with h | h
  · rw [h] at hi
    omega
  have twice : 2*(r-1) ∣ q-1 := by
    rw [he, hi, ← pow_succ']
    exact pow_dvd_pow 2 h
  have bad := (Nat.modEq_iff_dvd' (show 1 ≤ r by omega)).mp
    (((Nat.modEq_iff_dvd' (show 1 ≤ q by omega)).mpr twice).trans mod.symm)
  have := Nat.le_of_dvd (show 0 < r-1 by omega) bad
  omega

/-- All finite fields with q−1 a power of two, in the simple PSL₂ range. -/
theorem order_of_two_power {F : Type*} [Field F] [Finite F]
    (hq : 4 ≤ Nat.card F) {e : ℕ} (he : Nat.card F - 1 = 2 ^ e) :
    (Nat.card F).Prime ∨ Nat.card F = 9 := by
  let := Fintype.ofFinite F
  obtain ⟨r,_,n,hr,eq⟩ := FiniteField.card' F
  rw [← Nat.card_eq_fintype_card] at eq
  rcases Nat.even_or_odd (n : ℕ) with ⟨m,hm⟩ | ⟨m,hm⟩
  · right
    rw [hm, ← two_mul, mul_comm, pow_mul] at eq
    exact square_field_order hq eq he
  · left
    rw [hm] at eq
    exact (odd_field_order hq hr eq he).symm ▸ hr

/-- There is an odd prime divisor on at least one side of q. -/
theorem odd_prime_above {q e : ℕ} (hq : 4 ≤ q) (he : q-1 = 2^e) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ q+1 := by
  rcases odd_prime_or_two_power (Nat.succ_ne_zero q) with h | ⟨j,hj⟩
  · exact h
  have := neighbors (by omega : 2 ≤ q) he hj
  omega

end CatLib.PSL2Prime
