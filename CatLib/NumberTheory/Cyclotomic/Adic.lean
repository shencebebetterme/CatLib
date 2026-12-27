/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.NumberTheory.Cyclotomic.Congruence
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.RingTheory.Adjoin.FG
public import Mathlib.RingTheory.Filtration
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-! # Taylor values in the cyclotomic integers
-/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicAdic

open Polynomial

variable {K : Type*} [Field K] [CharZero K]

/-- A series takes value `t` at `ζ - 1` in the completion of `ℤ[ζ]`. -/
def HasValue {A : Type*} [CommRing A] (x : PowerSeries ℤ) (ζ t : A) : Prop :=
  ∀ n : ℕ, ∃ c ∈ Algebra.adjoin ℤ {ζ},
    t - ∑ k ∈ Finset.range n, ((PowerSeries.coeff k x : ℤ) : A) * (ζ - 1) ^ k =
      (ζ - 1) ^ n * c

/-- The partial sums converge modulo every power of `p` in `ℤ[ζ]`. -/
def ConvergesAtPrime {A : Type*} [CommRing A] (x : PowerSeries ℤ) (ζ : A) (p : ℕ) (t : A) :
    Prop :=
  ∀ n : ℕ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ c ∈ Algebra.adjoin ℤ {ζ},
    t - ∑ k ∈ Finset.range N, ((PowerSeries.coeff k x : ℤ) : A) * (ζ - 1) ^ k =
      (p : A) ^ n * c

/-- If an integer `a` is a multiple of `ζ - 1` in `ℤ[ζ]`, where `ζ` is a primitive `p ^ e`-th
root of unity in `K` with `p` prime and `e ≠ 0`, then `p` divides `a`. -/
theorem natCast_dvd_of_eq_sub_one_mul {p e : ℕ} (hp : p.Prime) (he : e ≠ 0) {ζ : K}
    (hζ : IsPrimitiveRoot ζ (p ^ e)) {a : ℤ} {c : K} (hc : c ∈ Algebra.adjoin ℤ {ζ})
    (h : (a : K) = (ζ - 1) * c) : (p : ℤ) ∣ a := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hc
  obtain ⟨g, rfl⟩ := hc
  have hpos : 0 < p ^ e := pow_pos hp.pos e
  have h0 : aeval ζ (C a - (X - 1) * g) = 0 := by
    simp [h]
  have hdvd := cyclotomic_dvd_of_aeval_eq_zero hζ hpos h0
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he
  have : Fact p.Prime := ⟨hp⟩
  have h1 := eval_dvd (x := 1) hdvd
  rw [eval_one_cyclotomic_prime_pow] at h1
  simpa using h1

/-- Lemma 12.7 of Habiro's paper on the unified invariant, in elementary form: two power series
`x`, `y` over `ℤ` are equal as soon as, for infinitely many primes `p`, there are a root of unity
`ζ` of order a positive power of `p` and an element of `K` `t` such that both `∑ xₖ (ζ - 1)ᵏ` and
`∑ yₖ (ζ - 1)ᵏ` have the value `t`: for every `n` the difference between `t` and the `n`-th
partial sum is a multiple of `(ζ - 1) ^ n` in `ℤ[ζ]`. -/
theorem powerSeries_ext {x y : PowerSeries ℤ}
    (h : ∀ N : ℕ, ∃ p e : ℕ, N < p ∧ p.Prime ∧ e ≠ 0 ∧ ∃ ζ t : K, IsPrimitiveRoot ζ (p ^ e) ∧
      HasValue x ζ t ∧ HasValue y ζ t) :
    x = y := by
  ext m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    set a : ℤ := PowerSeries.coeff m x - PowerSeries.coeff m y with ha
    obtain ⟨p, e, hNp, hp, he, ζ, t, hζ, hx, hy⟩ := h a.natAbs
    obtain ⟨c₁, hc₁, h₁⟩ := hx (m + 1)
    obtain ⟨c₂, hc₂, h₂⟩ := hy (m + 1)
    have hζ1 : ζ - 1 ≠ 0 := by
      have : 1 < p ^ e := Nat.one_lt_pow he hp.one_lt
      exact sub_ne_zero.mpr (hζ.ne_one this)
    have hsum : ∑ k ∈ Finset.range m, ((PowerSeries.coeff k x : ℤ) : K) * (ζ - 1) ^ k =
        ∑ k ∈ Finset.range m, ((PowerSeries.coeff k y : ℤ) : K) * (ζ - 1) ^ k :=
      Finset.sum_congr rfl fun k hk => by rw [ih k (Finset.mem_range.mp hk)]
    rw [Finset.sum_range_succ] at h₁ h₂
    have key : (a : K) = (ζ - 1) * (c₂ - c₁) := by
      have h3 : (a : K) * (ζ - 1) ^ m = (ζ - 1) ^ m * ((ζ - 1) * (c₂ - c₁)) := by
        rw [ha]
        push_cast
        linear_combination h₂ - h₁ - hsum
      exact mul_left_cancel₀ (pow_ne_zero m hζ1) (by rw [← h3]; ring)
    have hdvd := natCast_dvd_of_eq_sub_one_mul hp he hζ (Subalgebra.sub_mem _ hc₂ hc₁) key
    have ha0 : a = 0 := Int.eq_zero_of_abs_lt_dvd hdvd (by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast hNp)
    exact sub_eq_zero.mp ha0

/-- For an element `ζ` of a commutative ring with `ζ ^ (p ^ e) = 1`, `p` prime, the power
`(ζ - 1) ^ (p ^ e)` is a multiple of `p` in `ℤ[ζ]`. -/
theorem exists_sub_one_pow_eq_natCast_mul {A : Type*} [CommRing A] {p e : ℕ} (hp : p.Prime)
    {ζ : A} (hζ : ζ ^ p ^ e = 1) :
    ∃ u ∈ Algebra.adjoin ℤ {ζ}, (ζ - 1) ^ p ^ e = (p : A) * u := by
  let z : Algebra.adjoin ℤ {ζ} := ⟨ζ, Algebra.subset_adjoin (Set.mem_singleton ζ)⟩
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq hp (z - 1) 1 e
  refine ⟨-((z - 1) * r : Algebra.adjoin ℤ {ζ}), Subalgebra.neg_mem _ (SetLike.coe_mem _), ?_⟩
  have h := congrArg (Subtype.val : Algebra.adjoin ℤ {ζ} → A) hr
  simp only [sub_add_cancel, one_pow, mul_one] at h
  push_cast at h
  have hz : (z : A) = ζ := rfl
  rw [hz, hζ] at h
  push_cast
  rw [hz]
  linear_combination -h

/-- For a root `ζ` of the `p ^ e`-th cyclotomic polynomial in a commutative ring, with `p` prime
and `e ≠ 0`, the prime `p` is a multiple of `ζ - 1` in `ℤ[ζ]`. -/
theorem exists_natCast_eq_sub_one_mul {A : Type*} [CommRing A] {p e : ℕ} (hp : p.Prime)
    (he : e ≠ 0) {ζ : A} (hζ : aeval ζ (cyclotomic (p ^ e) ℤ) = 0) :
    ∃ v ∈ Algebra.adjoin ℤ {ζ}, (p : A) = (ζ - 1) * v := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨G, hG⟩ := X_sub_C_dvd_sub_C_eval (a := (1 : ℤ)) (p := cyclotomic (p ^ (k + 1)) ℤ)
  rw [eval_one_cyclotomic_prime_pow] at hG
  refine ⟨-aeval ζ G, Subalgebra.neg_mem _ (aeval_mem_adjoin_singleton ℤ ζ), ?_⟩
  have h := congrArg (aeval ζ) hG
  simp only [map_sub, hζ, map_mul, aeval_X, aeval_C, map_one] at h
  have hp' : (algebraMap ℤ A) (p : ℤ) = (p : A) := by simp
  rw [hp'] at h
  linear_combination -h

/-- A primitive `n`-th root of unity in `K` is a root of the `n`-th cyclotomic polynomial. -/
theorem aeval_cyclotomic_eq_zero {n : ℕ} (hn : 0 < n) {ζ : K} (hζ : IsPrimitiveRoot ζ n) :
    aeval ζ (cyclotomic n ℤ) = 0 := by
  rw [cyclotomic_eq_minpoly hζ hn]
  exact minpoly.aeval ℤ ζ

/-- If `n` is not a prime power, then `ζ - 1` is a unit of `ℤ[ζ]` for every root `ζ` of the
`n`-th cyclotomic polynomial: the `(ζ - 1)`-adic completion of `ℤ[ζ]` is then zero. -/
theorem exists_sub_one_mul_eq_one {A : Type*} [CommRing A] {n : ℕ}
    (hn : ∀ {p : ℕ}, p.Prime → ∀ k : ℕ, p ^ k ≠ n) {ζ : A}
    (hζ : aeval ζ (cyclotomic n ℤ) = 0) : ∃ v ∈ Algebra.adjoin ℤ {ζ}, (ζ - 1) * v = 1 := by
  obtain ⟨G, hG⟩ := X_sub_C_dvd_sub_C_eval (a := (1 : ℤ)) (p := cyclotomic n ℤ)
  rw [eval_one_cyclotomic_not_prime_pow hn] at hG
  refine ⟨-aeval ζ G, Subalgebra.neg_mem _ (aeval_mem_adjoin_singleton ℤ ζ), ?_⟩
  have h := congrArg (aeval ζ) hG
  simp only [map_sub, hζ, map_mul, aeval_X, map_one] at h
  linear_combination h

/-- The ring `ℤ[ζ]` generated by a single element is Noetherian. -/
theorem isNoetherianRing_adjoin_singleton {A : Type*} [CommRing A] (ζ : A) :
    IsNoetherianRing (Algebra.adjoin ℤ {ζ}) := by
  classical
  have h : (Algebra.adjoin ℤ ({ζ} : Set A)).FG := by
    have := Subalgebra.fg_adjoin_finset (R := ℤ) ({ζ} : Finset A)
    simpa using this
  have : Algebra.FiniteType ℤ (Algebra.adjoin ℤ ({ζ} : Set A)) :=
    (Subalgebra.fg_iff_finiteType _).mp h
  exact Algebra.FiniteType.isNoetherianRing ℤ _

/-- For a primitive `p ^ e`-th root of unity `ζ` in `K` (`p` prime, `e ≠ 0`), only `0` is a
multiple of `(ζ - 1) ^ n` in `ℤ[ζ]` for every `n`: the `(ζ - 1)`-adic topology of `ℤ[ζ]` is
separated. -/
theorem eq_zero_of_forall_eq_sub_one_pow_mul {p e : ℕ} (hp : p.Prime) (he : e ≠ 0) {ζ : K}
    (hζ : IsPrimitiveRoot ζ (p ^ e)) {d : K}
    (h : ∀ n : ℕ, ∃ c ∈ Algebra.adjoin ℤ {ζ}, d = (ζ - 1) ^ n * c) : d = 0 := by
  have := isNoetherianRing_adjoin_singleton ζ
  let z : Algebra.adjoin ℤ {ζ} := ⟨ζ, Algebra.subset_adjoin (Set.mem_singleton ζ)⟩
  have htop : Ideal.span {z - 1} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    intro hu
    obtain ⟨c, hc⟩ := hu.exists_right_inv
    have h1 : ((1 : ℤ) : K) = (ζ - 1) * (c : K) := by
      have := congrArg (Subtype.val : Algebra.adjoin ℤ {ζ} → K) hc
      push_cast at this
      simpa using this.symm
    have := natCast_dvd_of_eq_sub_one_mul hp he hζ c.2 h1
    have h2 : (p : ℤ) = 1 := by
      rcases Int.isUnit_iff.mp (isUnit_of_dvd_one this) with h | h
      · exact h
      · have : (0 : ℤ) ≤ p := Int.natCast_nonneg p
        omega
    exact hp.one_lt.ne' (by exact_mod_cast h2)
  have hbot := Ideal.iInf_pow_eq_bot_of_isDomain (Ideal.span {z - 1}) htop
  obtain ⟨c₀, hc₀, h₀⟩ := h 0
  have hd : d = ((⟨c₀, hc₀⟩ : Algebra.adjoin ℤ {ζ}) : K) := by simpa using h₀
  have hmem : (⟨c₀, hc₀⟩ : Algebra.adjoin ℤ {ζ}) ∈ (⨅ i, Ideal.span {z - 1} ^ i : Ideal _) := by
    rw [Ideal.mem_iInf]
    intro n
    obtain ⟨c, hc, hn⟩ := h n
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    refine ⟨⟨c, hc⟩, Subtype.ext ?_⟩
    push_cast
    have hd' : d = c₀ := hd
    rw [← hd', hn]
  rw [hbot, Ideal.mem_bot] at hmem
  rw [hd, hmem]
  rfl

/-- For a primitive `p ^ e`-th root of unity `ζ` in `K` (`p` prime, `e ≠ 0`), a series
`∑ aₖ (ζ - 1)ᵏ` with integer coefficients has at most one value: if `t` and `t'` both differ
from every `n`-th partial sum by a multiple of `(ζ - 1) ^ n` in `ℤ[ζ]`, then `t = t'`. -/
theorem HasValue.unique {p e : ℕ} (hp : p.Prime) (he : e ≠ 0) {ζ : K}
    (hζ : IsPrimitiveRoot ζ (p ^ e)) {x : PowerSeries ℤ} {t t' : K}
    (h : HasValue x ζ t) (h' : HasValue x ζ t') : t = t' := by
  refine sub_eq_zero.mp (eq_zero_of_forall_eq_sub_one_pow_mul hp he hζ fun n => ?_)
  obtain ⟨c, hc, hn⟩ := h n
  obtain ⟨c', hc', hn'⟩ := h' n
  exact ⟨c - c', Subalgebra.sub_mem _ hc hc', by linear_combination hn - hn'⟩

/-- The difference of two partial sums of `∑ aₖ (ζ - 1)ᵏ` is a multiple of the lower power of
`ζ - 1` in `ℤ[ζ]`. -/
theorem exists_sum_range_sub_sum_range {A : Type*} [CommRing A] (ζ : A) (a : ℕ → ℤ) {n N : ℕ}
    (h : n ≤ N) : ∃ c ∈ Algebra.adjoin ℤ {ζ},
      ∑ k ∈ Finset.range N, (a k : A) * (ζ - 1) ^ k -
        ∑ k ∈ Finset.range n, (a k : A) * (ζ - 1) ^ k = (ζ - 1) ^ n * c := by
  have hz : ζ - 1 ∈ Algebra.adjoin ℤ {ζ} :=
    Subalgebra.sub_mem _ (Algebra.subset_adjoin (Set.mem_singleton ζ)) (Subalgebra.one_mem _)
  refine ⟨∑ k ∈ Finset.Ico n N, (a k : A) * (ζ - 1) ^ (k - n), Subalgebra.sum_mem _ fun k _ =>
    Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ _) (Subalgebra.pow_mem _ hz _), ?_⟩
  rw [← Finset.sum_Ico_eq_sub _ h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : n ≤ k := (Finset.mem_Ico.mp hk).1
  have : (ζ - 1) ^ k = (ζ - 1) ^ n * (ζ - 1) ^ (k - n) := by
    rw [← pow_add, Nat.add_sub_cancel' hk']
  rw [this]
  ring

/-- For a primitive `p ^ e`-th root of unity `ζ` in `K` (`p` prime, `e ≠ 0`), the series
`∑ aₖ (ζ - 1)ᵏ` has the value `t` modulo the powers of `ζ - 1` in `ℤ[ζ]` if and only if its
partial sums converge `p`-adically to `t` in `ℤ[ζ]`: for every `n`, all partial sums from some
index on differ from `t` by a multiple of `p ^ n`. -/
theorem hasValue_iff_convergesAtPrime {p e : ℕ} (hp : p.Prime) (he : e ≠ 0) {ζ : K}
    (hζ : IsPrimitiveRoot ζ (p ^ e)) (x : PowerSeries ℤ) (t : K) :
    HasValue x ζ t ↔ ConvergesAtPrime x ζ p t := by
  let a := fun i => PowerSeries.coeff i x
  unfold HasValue ConvergesAtPrime
  have hz : ζ - 1 ∈ Algebra.adjoin ℤ {ζ} :=
    Subalgebra.sub_mem _ (Algebra.subset_adjoin (Set.mem_singleton ζ)) (Subalgebra.one_mem _)
  constructor
  · intro h n
    obtain ⟨u, hu, hpu⟩ := exists_sub_one_pow_eq_natCast_mul hp hζ.pow_eq_one
    refine ⟨p ^ e * n, fun N hN => ?_⟩
    obtain ⟨c, hc, hN'⟩ := h N
    refine ⟨u ^ n * (ζ - 1) ^ (N - p ^ e * n) * c, Subalgebra.mul_mem _ (Subalgebra.mul_mem _
      (Subalgebra.pow_mem _ hu _) (Subalgebra.pow_mem _ hz _)) hc, ?_⟩
    have : (ζ - 1) ^ N = ((ζ - 1) ^ p ^ e) ^ n * (ζ - 1) ^ (N - p ^ e * n) := by
      rw [← pow_mul, ← pow_add, Nat.add_sub_cancel' hN]
    rw [hN', this, hpu]
    ring
  · intro h n
    obtain ⟨v, hv, hpv⟩ :=
      exists_natCast_eq_sub_one_mul hp he (aeval_cyclotomic_eq_zero (pow_pos hp.pos e) hζ)
    obtain ⟨N₀, hN₀⟩ := h n
    obtain ⟨c, hc, hN⟩ := hN₀ (max N₀ n) (le_max_left _ _)
    obtain ⟨c', hc', hdiff⟩ := exists_sum_range_sub_sum_range ζ a (le_max_right N₀ n)
    refine ⟨v ^ n * c + c', Subalgebra.add_mem _ (Subalgebra.mul_mem _
      (Subalgebra.pow_mem _ hv _) hc) hc', ?_⟩
    rw [hpv, mul_pow] at hN
    linear_combination hN + hdiff

end CatLib.CyclotomicAdic
