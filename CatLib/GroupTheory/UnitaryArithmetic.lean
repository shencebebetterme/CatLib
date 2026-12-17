/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:22:38 +08:00
-/
module

public import CatLib.GroupTheory.SymplecticArithmetic
public import CatLib.GroupTheory.PSLPrimeOrder
import Mathlib.NumberTheory.Bertrand

/-! # The large odd degree in the unitary prime test

Choose an odd prime d strictly between n/2 and n, and a prime p
for which q has order 2d. Only the d-th factor in the order of
GLₙ(q²) can contribute to the p-part. Removing q+1 from qᵈ+1 bounds
that part strictly below the affine degree of the hyperbolic subgroup.
-/

public section
namespace CatLib.Unitary
open Matrix Subgroup
open scoped MatrixGroups

universe w
variable {F S : Type*} [Field F] [Finite F] [Group S] [Finite S]
variable {q p d n : ℕ}

theorem choose_unitary_degree (hn : 4 ≤ n) (hq : 2 ≤ q) (exc : 2 < q ∨ 6 ≤ n) :
    ∃ d p : ℕ, 3 ≤ d ∧ Odd d ∧ d < n ∧ n < 2*d ∧ p.Prime ∧ ¬ p ∣ q ∧ p ≠ 2 ∧
      (∀ i : ℕ, p ∣ q^i - 1 ↔ 2*d ∣ i) := by
  obtain ⟨d,hd,lo,hi⟩ := Nat.exists_prime_lt_and_le_two_mul (n/2) (by omega)
  have odd := hd.odd_of_ne_two (by omega)
  have hm := Nat.odd_iff.mp odd
  obtain ⟨p,hp,cop,nt,ord⟩ := SymplecticPrime.twice_prime_order hq hd odd (by omega)
  exact ⟨d,p,by omega,odd,by omega,by omega,hp,cop,nt,ord⟩

omit [Group S] [Finite S] in
theorem unitary_order_factor (card : Nat.card F = q^2) (hd : 3 ≤ d) (lo : d ≤ n)
    (hi : n < 2*d) (hp : p.Prime) (cop : ¬ p ∣ q)
    (ord : ∀ i : ℕ, p ∣ q^i - 1 ↔ 2*d ∣ i) (gl : Nat.card S ∣ Nat.card (GL (Fin n) F)) :
    ∃ a : ℕ, ¬ p ∣ a ∧ Nat.card S ∣ a * (q^(2*d)-1) := by
  have cop' : ¬ p ∣ Nat.card F := by rw [card]; exact fun h => cop (hp.dvd_of_dvd_pow h)
  have order (i : ℕ) : p ∣ Nat.card F ^ i - 1 ↔ d ∣ i := by
    rw [card, ← pow_mul, ord, Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)]
  obtain ⟨a,ha,e⟩ := PSLPrime.gl_order_factor (by omega) lo hi hp cop' order
  rw [card, ← pow_mul] at e
  exact ⟨a,ha,gl.trans e.dvd⟩

/-- A p-power divisor of the group order is smaller than the size
of the translation group in the hyperbolic copy of SL. -/
theorem unitary_small_part (hq : 2 ≤ q) (hd : 3 ≤ d) (odd : Odd d) (lo : d < n)
    (hp : p.Prime) (ord : ∀ i : ℕ, p ∣ q^i - 1 ↔ 2*d ∣ i)
    {i : ℕ} (div : p^i ∣ q^(2*d)-1) :
    p^i < (q^2)^(n/2-1) := by
  have even : d + 1 ≤ 2*(n/2) := by have := Nat.odd_iff.mp odd; omega
  have minus : ¬ p ∣ q^d-1 := by
    rw [ord]
    intro h
    have := Nat.le_of_dvd (by omega : 0 < d) h
    omega
  have plus : ¬ p ∣ q+1 := by
    intro h
    have dv : p ∣ q^2-1 := by
      rw [show q^2 - 1 = (q+1)*(q-1) by simpa using Nat.sq_sub_sq q 1]
      exact dvd_mul_of_dvd_left h _
    have := Nat.le_of_dvd (by decide : 0 < 2) ((ord 2).mp dv)
    omega
  have eq : q^(2*d)-1 = (q^d-1)*(q^d+1) := by
    rw [mul_comm 2, pow_mul, mul_comm]
    simpa using Nat.sq_sub_sq (q^d) 1
  rw [eq] at div
  have a := ((hp.coprime_iff_not_dvd.mpr minus).pow_left i).dvd_of_dvd_mul_left div
  have b : q+1 ∣ q^d+1 := by simpa using odd.nat_add_dvd_pow_add_pow q 1
  have le := Nat.le_of_dvd (Nat.succ_pos _)
    (((hp.coprime_iff_not_dvd.mpr plus).pow_left i).mul_dvd_of_dvd_of_dvd a b)
  rw [← pow_mul]
  apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by omega : 0 < q)
    (show d-1 ≤ 2*(n/2-1) by omega))
  have high : 1 < q^(d-1) := one_lt_pow₀ (by omega) (by omega)
  by_contra! e
  have c := (Nat.mul_le_mul_right (q+1) e).trans le
  rw [Nat.mul_add, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d), mul_one] at c
  omega

end CatLib.Unitary
