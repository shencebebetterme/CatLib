/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:05:01 +08:00
-/
module

public import CatLib.NumberTheory.CyclotomicElevenPairing
public import CatLib.NumberTheory.CodegreeNorm
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-! # Small square factors in quintic d-number norms

In the situation of Palcoux, *Grothendieck rings of complex fusion
categories, rank 5*, §14.2 (pp. 28–29), the discriminant has only the
prime factor eleven. Here we use the trace pairing directly. If a prime
divides the norm then it divides every integral trace pairing with that
element. Thus its fifth power divides the norm multiplied by the fifth
power of eleven, with no local ramification argument.
-/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicEleven
open Finset
open scoped ComplexConjugate IntermediateField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
variable {ζ : ℂ} (h : IsPrimitiveRoot ζ 11)

variable {F : Fin 5 → ℂ} {m : Fin 5 → ℤ} {N : ℤ}

include h

theorem conjugates_integral (i j : Fin 5) : IsIntegral ℤ (conjugates ζ i j) := by
  have hi := (primitive h i).isIntegral (by decide)
  change IsIntegral ℤ (basisValue (ζ ^ (i.val + 1)) j)
  rw [basisValue, conjugate_power (primitive h i) (show j.val + 1 ≤ 11 by omega)]
  exact (hi.pow _).add (hi.pow _)

private theorem trace_product
    (rep : ∀ i, F i = ∑ j, (m j : ℂ) * conjugates ζ i j) (k : Fin 5) :
    ∑ i, F i * conjugates ζ i k = ((11 * m k - 2 * ∑ j, m j : ℤ) : ℂ) := by
  simp_rw [rep, sum_mul, mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum, trace_pairing h]
  have eq (j : Fin 5) :
      (m j : ℂ) * (if j = k then 9 else -2) =
        (if j = k then (11 : ℂ) * m j else 0) - 2 * m j := by split <;> ring
  simp_rw [eq, sum_sub_distrib, ← mul_sum]
  simp

private theorem trace_divisible {p : ℤ} (prime : Prime p) (dvd : p ∣ N) (nz : N ≠ 0)
    (norm : ∏ i, F i = (N : ℂ)) (ratios : ∀ i j, IsIntegral ℤ (F i / F j))
    (rep : ∀ i, F i = ∑ j, (m j : ℂ) * conjugates ζ i j) (k : Fin 5) :
    p ∣ 11 * m k - 2 * ∑ j, m j := by
  let t := 11 * m k - 2 * ∑ j, m j
  have int (j : Fin 5) : IsIntegral ℤ ((t : ℂ) / F j) := by
    rw [show (t : ℂ) = _ from (trace_product h rep k).symm, Finset.sum_div]
    refine IsIntegral.sum _ fun i _ => ?_
    rw [mul_div_right_comm]
    exact (ratios i j).mul (conjugates_integral h i k)
  have all : IsIntegral ℤ (∏ j, (t : ℂ) / F j) := IsIntegral.prod _ (fun j _ => int j)
  rw [prod_div_distrib, prod_const, card_univ, Fintype.card_fin, norm] at all
  apply prime.dvd_of_dvd_pow (n := 5)
  exact dvd.trans (dvd_of_integral_div nz (by rw [Int.cast_pow]; exact all))

theorem prime_power_dvd {p : ℤ} (prime : Prime p) (dvd : p ∣ N) (nz : N ≠ 0)
    (norm : ∏ i, F i = (N : ℂ)) (ratios : ∀ i j, IsIntegral ℤ (F i / F j))
    (rep : ∀ i, F i = ∑ j, (m j : ℂ) * conjugates ζ i j) :
    p ^ 5 ∣ 11 ^ 5 * N := by
  have d := trace_divisible h prime dvd nz norm ratios rep
  have sum : p ∣ ∑ j, m j := by
    have t := dvd_sum (s := univ) (fun j _ => d j)
    rw [sum_sub_distrib, ← Finset.mul_sum, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat, show (11 : ℤ) * (∑ j, m j) - 5 * (2 * ∑ j, m j) =
        ∑ j, m j by ring] at t
    exact t
  have coeff (k : Fin 5) : p ∣ 11 * m k := by
    simpa using dvd_add (d k) (dvd_mul_of_dvd_right sum 2)
  choose a ha using coeff
  have pp : (p : ℂ) ≠ 0 := by exact_mod_cast prime.ne_zero
  have int (i : Fin 5) : IsIntegral ℤ (11 * F i / p) := by
    rw [rep, mul_sum, Finset.sum_div]
    refine IsIntegral.sum _ fun j _ => ?_
    rw [← mul_assoc, ← Int.cast_ofNat (n := 11), ← Int.cast_mul, ha, Int.cast_mul,
      mul_assoc, mul_div_cancel_left₀ _ pp]
    exact (isIntegral_intCast _).mul (conjugates_integral h i j)
  have all : IsIntegral ℤ (∏ j, 11 * F j / p) := IsIntegral.prod _ (fun j _ => int j)
  rw [prod_div_distrib, prod_mul_distrib, prod_const, prod_const, card_univ,
    Fintype.card_fin, norm] at all
  exact dvd_of_integral_div (pow_ne_zero 5 prime.ne_zero) (by push_cast; norm_num at all; exact all)

/-- In the range below the next power of eleven, an odd square factor
on top of the discriminant must be a unit. -/
theorem unit_of_small_norm {r : ℤ} (disc : N = 11 ^ 4 * r ^ 2) (odd : Odd N)
    (lt : N < 11 ^ 6) (norm : ∏ i, F i = (N : ℂ))
    (ratios : ∀ i j, IsIntegral ℤ (F i / F j))
    (rep : ∀ i, F i = ∑ j, (m j : ℂ) * conjugates ζ i j) : IsUnit r := by
  have nz : N ≠ 0 := by rw [Int.odd_iff] at odd; omega
  have div := fun {p : ℤ} (hp : Prime p) => fun hd =>
    prime_power_dvd h hp hd nz norm ratios rep
  have small : |r| < 11 := by
    by_contra! ge
    have a := mul_self_le_mul_self (by norm_num : (0 : ℤ) ≤ 11) ge
    rw [← sq, ← sq, sq_abs] at a
    rw [disc] at lt
    omega
  have hoop : Odd r := by
    rw [disc, pow_two r] at odd
    exact (Int.odd_mul.mp (Int.odd_mul.mp odd).2).1
  have oabs : |r| % 2 = 1 := by
    rw [Int.odd_iff] at hoop
    rcases le_total r 0 with t | t
    · rw [abs_of_nonpos t]; omega
    · rw [abs_of_nonneg t]; omega
  have split : |r| = 1 ∨ |r| = 3 ∨ |r| = 5 ∨ |r| = 7 ∨ |r| = 9 :=
    by have := abs_nonneg r; omega
  rcases split with e | e | e | e | e
  · rw [Int.isUnit_iff]
    exact abs_eq (by decide : (0 : ℤ) ≤ 1) |>.mp e
  all_goals rw [disc, ← sq_abs, e] at div
  · exact False.elim ((by decide : ¬ (3 : ℤ) ^ 5 ∣ 11 ^ 5 * (11 ^ 4 * 3 ^ 2))
      (div Int.prime_three (by decide)))
  · exact False.elim ((by decide : ¬ (5 : ℤ) ^ 5 ∣ 11 ^ 5 * (11 ^ 4 * 5 ^ 2))
      (div (Int.prime_iff_natAbs_prime.mpr (by decide)) (by decide)))
  · exact False.elim ((by decide : ¬ (7 : ℤ) ^ 5 ∣ 11 ^ 5 * (11 ^ 4 * 7 ^ 2))
      (div (Int.prime_iff_natAbs_prime.mpr (by decide)) (by decide)))
  · exact False.elim ((by decide : ¬ (3 : ℤ) ^ 5 ∣ 11 ^ 5 * (11 ^ 4 * 9 ^ 2))
      (div Int.prime_three (by decide)))

end CatLib.CyclotomicEleven
