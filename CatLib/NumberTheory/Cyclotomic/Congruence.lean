/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Tactic.LinearCombination

/-! # Cyclotomic congruences and multiplicity in characteristic zero
-/

@[expose] public section
noncomputable section
namespace CatLib

open Polynomial

/-- Distinct cyclotomic polynomials over `ℤ` have no common divisors but units. -/
theorem isRelPrime_cyclotomic {d e : ℕ} (hd : 0 < d) (he : 0 < e) (hde : d ≠ e) :
    IsRelPrime (cyclotomic d ℤ) (cyclotomic e ℤ) := by
  rw [(cyclotomic.irreducible hd).isRelPrime_iff_not_dvd]
  intro h
  exact hde (cyclotomic_injective (R := ℤ) (eq_of_monic_of_associated (cyclotomic.monic d ℤ)
    (cyclotomic.monic e ℤ) ((cyclotomic.irreducible hd).associated_of_dvd
      (cyclotomic.irreducible he) h)))

/-! ### Congruences modulo a prime -/

/-- For a prime `p` and `e ≥ 1`, over `ℤ/p` the polynomial `Φ_{n p^e}` is a power `Φ_n ^ c`
with `p ^ e ≤ 2 c`. -/
theorem exists_cyclotomic_mul_prime_pow_eq_pow_zmod {p : ℕ} [hp : Fact p.Prime] (n : ℕ) {e : ℕ}
    (he : 0 < e) : ∃ c : ℕ, p ^ e ≤ 2 * c ∧
      cyclotomic (n * p ^ e) (ZMod p) = cyclotomic n (ZMod p) ^ c := by
  induction e, he using Nat.le_induction with
  | base =>
    rw [pow_one]
    by_cases hn : p ∣ n
    · exact ⟨p, by omega, cyclotomic_mul_prime_dvd_eq_pow (ZMod p) hn⟩
    · exact ⟨p - 1, by have := hp.out.two_le; omega,
        cyclotomic_mul_prime_eq_pow_of_not_dvd (ZMod p) hn⟩
  | succ e he ih =>
    obtain ⟨c, hc, h⟩ := ih
    refine ⟨c * p, ?_, ?_⟩
    · calc p ^ (e + 1) = p ^ e * p := pow_succ _ _
        _ ≤ 2 * c * p := Nat.mul_le_mul_right _ hc
        _ = 2 * (c * p) := by ring
    · have hdvd : p ∣ n * p ^ e := Dvd.dvd.mul_left (dvd_pow_self p (by omega)) n
      rw [pow_succ, ← mul_assoc, cyclotomic_mul_prime_dvd_eq_pow (ZMod p) hdvd, h, pow_mul]

/-- For a prime `p` and `e ≥ 1`, `Φ_{n p^e} ≡ Φ_n ^ c` modulo `p` in `ℤ[q]` for some `c` with
`p ^ e ≤ 2 c`. -/
theorem exists_C_dvd_cyclotomic_mul_prime_pow_sub {p : ℕ} (hp : p.Prime) (n : ℕ) {e : ℕ}
    (he : 0 < e) : ∃ c : ℕ, p ^ e ≤ 2 * c ∧
      C (p : ℤ) ∣ cyclotomic (n * p ^ e) ℤ - cyclotomic n ℤ ^ c := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨c, hc, h⟩ := exists_cyclotomic_mul_prime_pow_eq_pow_zmod (p := p) n he
  refine ⟨c, hc, (C_dvd_iff_dvd_coeff _ _).mpr fun i => ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h2 : (cyclotomic (n * p ^ e) ℤ - cyclotomic n ℤ ^ c).map (Int.castRingHom (ZMod p)) = 0 := by
    rw [Polynomial.map_sub, Polynomial.map_pow, map_cyclotomic, map_cyclotomic, h, sub_self]
  have h3 : ((cyclotomic (n * p ^ e) ℤ - cyclotomic n ℤ ^ c).map
      (Int.castRingHom (ZMod p))).coeff i = 0 := by rw [h2, coeff_zero]
  rwa [coeff_map, eq_intCast] at h3

/-- For a prime `p`, `e ≥ 1` and `2 j ≤ p ^ e`, the polynomial `Φ_{n p^e}` lies in the ideal
`(p, Φ_n ^ j)` of `ℤ[q]`. -/
theorem cyclotomic_mul_prime_pow_mem_span_pair {p : ℕ} (hp : p.Prime) (n : ℕ) {e j : ℕ}
    (he : 0 < e) (hj : 2 * j ≤ p ^ e) :
    cyclotomic (n * p ^ e) ℤ ∈ Ideal.span {C (p : ℤ), cyclotomic n ℤ ^ j} := by
  obtain ⟨c, hc, w, hw⟩ := exists_C_dvd_cyclotomic_mul_prime_pow_sub hp n he
  rw [Ideal.mem_span_pair]
  refine ⟨w, cyclotomic n ℤ ^ (c - j), ?_⟩
  rw [← pow_add, Nat.sub_add_cancel (by omega)]
  linear_combination -hw

/-- For a prime `p`, some power of `Φ_n` lies in the ideal `(p, Φ_{n p})` of `ℤ[q]`. -/
theorem exists_cyclotomic_pow_mem_span_pair {p : ℕ} (hp : p.Prime) (n : ℕ) :
    ∃ c : ℕ, cyclotomic n ℤ ^ c ∈ Ideal.span {C (p : ℤ), cyclotomic (n * p) ℤ} := by
  obtain ⟨c, -, w, hw⟩ := exists_C_dvd_cyclotomic_mul_prime_pow_sub hp n (e := 1) one_pos
  rw [pow_one] at hw
  exact ⟨c, Ideal.mem_span_pair.mpr ⟨-w, 1, by linear_combination hw⟩⟩

/-! ### Vanishing at roots of unity -/

/-- A polynomial over `ℤ` vanishing at a primitive `n`-th root of unity of a field of
characteristic zero is divisible by `Φ_n`. -/
theorem cyclotomic_dvd_of_aeval_eq_zero {K : Type*} [Field K] [CharZero K] {ζ : K} {n : ℕ}
    (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n) {P : ℤ[X]} (h : aeval ζ P = 0) :
    cyclotomic n ℤ ∣ P := by
  rw [cyclotomic_eq_minpoly hζ hn]
  exact minpoly.isIntegrallyClosed_dvd (hζ.isIntegral hn) h

/-- A polynomial over `ℤ` vanishing to order `i` at a primitive `n`-th root of unity of a field
of characteristic zero is divisible by `Φ_n ^ i`. -/
theorem cyclotomic_pow_dvd_of_X_sub_C_pow_dvd_map {K : Type*} [Field K] [CharZero K] {ζ : K}
    {n : ℕ} (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n) (i : ℕ) {P : ℤ[X]}
    (h : (X - C ζ) ^ i ∣ P.map (algebraMap ℤ K)) : cyclotomic n ℤ ^ i ∣ P := by
  induction i generalizing P with
  | zero => simp
  | succ i ih =>
    have h1 : aeval ζ P = 0 := by
      have h2 : (X - C ζ) ∣ P.map (algebraMap ℤ K) :=
        (dvd_pow_self _ (Nat.succ_ne_zero i)).trans h
      rw [dvd_iff_isRoot] at h2
      rw [← eval_map_algebraMap]
      exact h2
    obtain ⟨P', rfl⟩ := cyclotomic_dvd_of_aeval_eq_zero hζ hn h1
    rw [pow_succ']
    refine mul_dvd_mul_left _ (ih ?_)
    rw [Polynomial.map_mul, map_cyclotomic] at h
    obtain ⟨u, hu⟩ : (X - C ζ) ∣ cyclotomic n K := dvd_iff_isRoot.mpr (hζ.isRoot_cyclotomic hn)
    have hu' : ¬ (X - C ζ) ∣ u := by
      rintro ⟨w, hw⟩
      have : NeZero (n : K) := ⟨Nat.cast_ne_zero.mpr hn.ne'⟩
      have hsq : Squarefree (cyclotomic n K) := (separable_cyclotomic n K).squarefree
      exact not_isUnit_X_sub_C ζ (hsq (X - C ζ) ⟨w, by rw [hu, hw]; ring⟩)
    rw [hu, mul_assoc, pow_succ', mul_dvd_mul_iff_left (X_sub_C_ne_zero ζ)] at h
    exact (prime_X_sub_C ζ).pow_dvd_of_dvd_mul_left i hu' h

end CatLib
