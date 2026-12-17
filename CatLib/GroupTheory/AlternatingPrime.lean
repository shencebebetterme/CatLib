/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:53:08 +08:00
-/
module

public import CatLib.GroupTheory.SimpleIndexBound
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.Nat.Multiplicity

/-! # The Howlett–Isaacs prime for alternating groups

The first infinite family of Howlett–Isaacs Theorem 2.1.
Bertrand's postulate produces a prime strictly between n/2 and n.
It divides the order of the alternating group exactly once.
-/

public section
namespace CatLib

universe w

private theorem prime_between_half_and_self {n : ℕ} (hn : 5 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ 2 < p ∧ p < n ∧ n < 2 * p := by
  obtain ⟨p, hp, low, high⟩ := Nat.exists_prime_lt_and_le_two_mul (n / 2) (by omega)
  rcases hp.eq_two_or_odd with h | h
  · omega
  exact ⟨p, hp, by omega, by omega, by omega⟩

private theorem square_not_dvd_factorial {n p : ℕ} (hn : 5 ≤ n) (hp : p.Prime)
    (hi : n < 2 * p) : ¬ p ^ 2 ∣ n.factorial := by
  have hlog : Nat.log p n < 2 := Nat.log_lt_of_lt_pow (by omega)
    (hi.trans_le (by rw [sq]; exact Nat.mul_le_mul_right _ hp.two_le))
  have hdiv : n / p < 2 := (Nat.div_lt_iff_lt_mul hp.pos).mpr hi
  rw [hp.pow_dvd_factorial_iff hlog, show Finset.Ico 1 2 = {1} by decide,
    Finset.sum_singleton, pow_one]
  exact hdiv.not_ge

/-- The argument only needs the order of the alternating group, so
it applies without constructing an isomorphism to that model. -/
theorem howlettIsaacs_of_alternating_order {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (nonab : ¬ IsMulCommutative S) {n : ℕ} (hn : 5 ≤ n)
    (card : 2 * Nat.card S = n.factorial) :
    ∃ p : ℕ, p.Prime ∧ p ∣ Nat.card S ∧ SatisfiesMp.{w} S p ∧ SatisfiesCp S p := by
  obtain ⟨p, hp, large, lt, hi⟩ := prime_between_half_and_self hn
  have dvd : p ∣ Nat.card S := by
    have h : p ∣ 2 * Nat.card S := card.symm ▸ Nat.dvd_factorial hp.pos lt.le
    exact (hp.dvd_mul.mp h).resolve_left fun d => large.not_ge (Nat.le_of_dvd (by decide) d)
  have sq : ¬ p ^ 2 ∣ Nat.card S := fun h =>
    square_not_dvd_factorial hn hp hi ((h.trans (dvd_mul_left _ 2)).trans card.dvd)
  have fac : ¬ Nat.card S ∣ p.factorial / 2 := by
    have hpos := Nat.factorial_pos p
    have hlt := Nat.factorial_lt_of_lt hp.pos lt
    have two := Nat.le_of_dvd hpos (Nat.dvd_factorial (by decide : 0 < 2) hp.two_le)
    intro h
    have := Nat.le_of_dvd (by omega : 0 < p.factorial / 2) h
    omega
  exact ⟨p, hp, dvd, howlettIsaacs_of_factorial nonab hp sq fac⟩

/-- Howlett and Isaacs, Theorem 2.1 for every alternating group
on at least five letters. -/
theorem howlettIsaacs_alternating {α : Type*} [DecidableEq α] [Fintype α]
    (hn : 5 ≤ Nat.card α) :
    ∃ p : ℕ, p.Prime ∧ p ∣ Nat.card (alternatingGroup α) ∧
      SatisfiesMp.{w} (alternatingGroup α) p ∧ SatisfiesCp (alternatingGroup α) p := by
  have : Nontrivial α := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  have : IsSimpleGroup (alternatingGroup α) := alternatingGroup.isSimpleGroup hn
  have nonab : ¬ IsMulCommutative (alternatingGroup α) := fun h =>
    top_ne_bot ((commutator_alternatingGroup_eq_top hn).symm.trans
      ((commutator_eq_bot_iff _).mpr h))
  exact howlettIsaacs_of_alternating_order nonab hn
    (two_mul_nat_card_alternatingGroup.trans Nat.card_perm)

end CatLib
