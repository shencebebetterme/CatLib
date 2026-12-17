/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 22:13:44 +08:00
-/
module

public import CatLib.GroupTheory.TwoPrimeSolvable
public import Mathlib.Data.Nat.Factorization.Defs

/-! # Prime divisors of a finite nonabelian simple group

Burnside's solvability theorem excludes any prescribed pair of primes
from accounting for the entire order of a nonsolvable group.
-/

public section
namespace CatLib

variable {S : Type*} [Group S] [Finite S]

/-- A finite nonsolvable group has a prime divisor outside any given pair.
The two specified primes may coincide. -/
theorem exists_prime_divisor_outside_pair (ns : ¬ Group.IsSolvable S)
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    ∃ r : ℕ, r.Prime ∧ r ∣ Nat.card S ∧ p ≠ r ∧ q ≠ r := by
  by_contra h
  apply ns
  let n := Nat.card S
  apply FiniteGroupCharacter.solvable_of_card_dvd_two_prime_powers
    (a := n.factorization p) (b := n.factorization q) hp hq
  have pn := pow_ne_zero (n.factorization p) hp.ne_zero
  have qn := pow_ne_zero (n.factorization q) hq.ne_zero
  rw [← Nat.factorization_le_iff_dvd Nat.card_pos.ne' (mul_ne_zero pn qn),
    Nat.factorization_mul pn qn, hp.factorization_pow, hq.factorization_pow, Finsupp.le_def]
  intro r
  rw [Finsupp.add_apply]
  by_cases pr : p = r
  · subst r
    rw [Finsupp.single_eq_same]
    exact Nat.le_add_right _ _
  by_cases qr : q = r
  · subst r
    rw [Finsupp.single_eq_same]
    exact Nat.le_add_left _ _
  have zero : n.factorization r = 0 := by
    by_contra ne
    have mem : r ∈ n.primeFactors := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff]
      exact ne
    exact h ⟨r, Nat.prime_of_mem_primeFactors mem, Nat.dvd_of_mem_primeFactors mem, pr, qr⟩
  exact zero.le.trans (Nat.zero_le _)

/-- The order of a finite nonabelian simple group has at least three distinct prime divisors. -/
theorem exists_three_prime_divisors_of_simple [IsSimpleGroup S] (nonab : ¬ IsMulCommutative S) :
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧
      p ∣ Nat.card S ∧ q ∣ Nat.card S ∧ r ∣ Nat.card S ∧ p ≠ q ∧ p ≠ r ∧ q ≠ r := by
  have ns : ¬ Group.IsSolvable S :=
    fun h => nonab (isMulCommutative_iff.mpr (IsSimpleGroup.comm_iff_isSolvable.mpr h))
  obtain ⟨p, hp, dp⟩ := Nat.exists_prime_and_dvd (Finite.one_lt_card_iff_nontrivial.mpr
    (inferInstance : Nontrivial S)).ne'
  obtain ⟨q, hq, dq, pq, _⟩ := exists_prime_divisor_outside_pair ns hp hp
  obtain ⟨r, hr, dr, pr, qr⟩ := exists_prime_divisor_outside_pair ns hp hq
  exact ⟨p, q, r, hp, hq, hr, dp, dq, dr, pq, pr, qr⟩

end CatLib
