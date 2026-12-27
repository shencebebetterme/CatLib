/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.NumberTheory.Habiro.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Algebra.Ring.GeomSum

/-! # Multiplicity of a root of unity in a finite q-Pochhammer symbol
-/

@[expose] public section
noncomputable section
namespace CatLib

open Polynomial

variable {R A : Type*} [CommRing R] [CommRing A]

/-- Over a commutative ring `A`, the image of `(q)_n` is divisible by `(q - ζ)^k` whenever
`ζ ^ r = 1` with `r ≥ 1` and `k * r ≤ n`. -/
theorem X_sub_C_pow_dvd_qPochhammer {ζ : A} {r : ℕ} (hr : 0 < r)
    (hζ : ζ ^ r = 1) {k n : ℕ} (hkn : k * r ≤ n) :
    (X - C ζ) ^ k ∣ qPochhammer X n := by
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := by
      rcases Nat.eq_zero_or_pos k with h | h
      · exact h
      · have : 0 < k * r := Nat.mul_pos h hr
        omega
    simp
  | succ m ih =>
    rw [qPochhammer_succ]
    by_cases hm : k * r ≤ m
    · exact Dvd.dvd.mul_right (ih hm) _
    · have hm' : m + 1 = k * r := by omega
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by
        rcases Nat.eq_zero_or_pos k with h | h
        · simp [h] at hm'
        · omega⟩
      have hkm : k' * r ≤ m := by
        have : (k' + 1) * r = k' * r + r := by ring
        omega
      rw [pow_succ]
      refine mul_dvd_mul (ih hkm) ?_
      have h1 : (X - C ζ) ∣ (X : A[X]) ^ (m + 1) - C ζ ^ (m + 1) := sub_dvd_pow_sub_pow _ _ _
      have h2 : ζ ^ (m + 1) = 1 := by rw [hm', mul_comm, pow_mul, hζ, one_pow]
      rw [← C_pow, h2, C_1] at h1
      rw [← neg_sub _ (1 : A[X])]
      exact (dvd_neg.mpr h1)

variable [Algebra R A] {ζ : A}

/-- The expansion at `ζ` of a multiple of `(q)_n` has no terms of degree `< k` in `q - ζ`,
provided `ζ` has finite order and `k * orderOf ζ ≤ n`. -/
theorem coeff_taylor_eq_zero_of_mem_qPochhammerIdeal
    (hζ : IsOfFinOrder ζ) {k n : ℕ} (hkn : k * orderOf ζ ≤ n) {p : R[X]}
    (hp : p ∈ qPochhammerIdeal R n) {j : ℕ} (hj : j < k) :
    (taylor ζ (p.map (algebraMap R A))).coeff j = 0 := by
  obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hp
  obtain ⟨u, hu⟩ := X_sub_C_pow_dvd_qPochhammer (A := A) (orderOf_pos_iff.mpr hζ)
    (pow_orderOf_eq_one ζ) hkn
  have hX : taylor ζ ((X - C ζ) ^ k) = X ^ k := by
    rw [taylor_pow]
    simp [taylor_apply]
  rw [Polynomial.map_mul, ← Polynomial.coe_mapRingHom, map_qPochhammer,
    Polynomial.coe_mapRingHom, Polynomial.map_X, hu,
    taylor_mul, taylor_mul, hX, mul_assoc, coeff_X_pow_mul']
  simp [Nat.not_le.mpr hj]

/-- Polynomials congruent modulo `(q)_n` have the same coefficients of `(q - ζ)^j`, `j < k`, in
their expansions at `ζ`, provided `ζ` has finite order and `k * orderOf ζ ≤ n`. -/
theorem coeff_taylor_eq_of_sub_mem_qPochhammerIdeal
    (hζ : IsOfFinOrder ζ) {k n : ℕ} (hkn : k * orderOf ζ ≤ n) {p r : R[X]}
    (h : p - r ∈ qPochhammerIdeal R n) {j : ℕ} (hj : j < k) :
    (taylor ζ (p.map (algebraMap R A))).coeff j =
      (taylor ζ (r.map (algebraMap R A))).coeff j := by
  have := coeff_taylor_eq_zero_of_mem_qPochhammerIdeal (A := A) hζ hkn h hj
  rwa [Polynomial.map_sub, map_sub, coeff_sub, sub_eq_zero] at this

end CatLib
