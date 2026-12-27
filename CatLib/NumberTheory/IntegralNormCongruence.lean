/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.Tactic.LinearCombination

/-! # Congruence rigidity for squared norms of algebraic integers
-/

@[expose] public section
noncomputable section
namespace CatLib
open scoped ComplexConjugate

/-- An integer `a` that is `b` times an algebraic integer is divisible by `b`. -/
theorem int_dvd_of_isIntegral {K : Type*} [Field K] [CharZero K] {a b : ℤ} (hb : b ≠ 0) {w : K} (hw : IsIntegral ℤ w)
    (h : (a : K) = b * w) : b ∣ a := by
  have hb' : (b : K) ≠ 0 := Int.cast_ne_zero.2 hb
  have hr : IsIntegral ℤ ((a : ℚ) / b) := by
    have h1 : algebraMap ℚ K ((a : ℚ) / b) = w := by
      rw [eq_ratCast]
      push_cast
      rw [h, mul_div_cancel_left₀ _ hb']
    rw [← h1] at hw
    exact isIntegral_algebraMap_iff.mp hw
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hr
  refine ⟨y, ?_⟩
  have hb'' : (b : ℚ) ≠ 0 := Int.cast_ne_zero.2 hb
  rw [eq_intCast, eq_div_iff hb''] at hy
  have : (a : ℚ) = ((b * y : ℤ) : ℚ) := by
    push_cast
    rw [← hy, mul_comm]
  exact_mod_cast this

/-- Two different powers of an integer `p ≥ 2` are not congruent modulo a power of `p` higher
than the smaller of them. -/
theorem not_pow_succ_dvd_pow_sub_pow {p : ℤ} (hp : 2 ≤ p) {a b : ℕ} (hab : a < b) :
    ¬ p ^ (a + 1) ∣ p ^ b - p ^ a := by
  intro h
  have hp0 : p ≠ 0 := by omega
  have e : p ^ b - p ^ a = p ^ a * (p ^ (b - a) - 1) := by
    rw [mul_sub, ← pow_add, Nat.add_sub_cancel' hab.le, mul_one]
  rw [e, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero a hp0)] at h
  have h1 : p ∣ p ^ (b - a) := dvd_pow_self p (by omega)
  have h2 : p ∣ 1 := by
    have := dvd_sub h1 h
    rwa [sub_sub_cancel] at this
  have := Int.le_of_dvd one_pos h2
  omega

/-- Two powers of an integer `p ≥ 2` that are congruent modulo a power of `p` higher than one
of them are equal. -/
theorem eq_of_pow_dvd_pow_sub_pow {p : ℤ} (hp : 2 ≤ p) {e m m₀ : ℕ} (hm₀ : m₀ < e)
    (h : p ^ e ∣ p ^ m - p ^ m₀) : m = m₀ := by
  rcases lt_trichotomy m m₀ with hlt | heq | hgt
  · exfalso
    refine not_pow_succ_dvd_pow_sub_pow hp hlt ?_
    rw [← neg_sub, dvd_neg]
    exact (pow_dvd_pow p (by omega)).trans h
  · exact heq
  · exfalso
    exact not_pow_succ_dvd_pow_sub_pow hp hgt ((pow_dvd_pow p (by omega)).trans h)


/-- Integral squared lengths of congruent algebraic integers agree modulo
the same integer. -/
theorem dvd_norm_sq_sub {x y u : ℂ} {a b d : ℤ} (hd : d ≠ 0)
    (hx : IsIntegral ℤ x) (hy : IsIntegral ℤ y) (hu : IsIntegral ℤ u)
    (he : x - y = d * u) (ha : ‖x‖ ^ 2 = a) (hb : ‖y‖ ^ 2 = b) : d ∣ a - b := by
  have hc : IsIntegral ℤ (conj x) := hx.map (starRingEnd ℂ).toIntAlgHom
  have hv : IsIntegral ℤ (conj u) := hu.map (starRingEnd ℂ).toIntAlgHom
  have he' : conj x - conj y = d * conj u := by rw [← map_sub, he, map_mul, map_intCast]
  apply int_dvd_of_isIntegral hd ((hu.mul hc).add (hy.mul hv))
  have ex : x * conj x = a := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ha]; simp
  have ey : y * conj y = b := by rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hb]; simp
  push_cast
  linear_combination (conj x) * he + y * he' - ex + ey

/-- If both squared lengths are powers of a fixed base, reduction beyond
the exponent of one length determines the other length as well. -/
theorem norm_sq_eq_of_pow_congruent {x y u : ℂ} {p : ℤ} (hp : 2 ≤ p)
    (hx : IsIntegral ℤ x) (hy : IsIntegral ℤ y) (hu : IsIntegral ℤ u)
    {a b e : ℕ} (hb : b < e) (he : x - y = (p ^ e : ℤ) * u)
    (ha : ‖x‖ ^ 2 = (p : ℝ) ^ a) (hyb : ‖y‖ ^ 2 = (p : ℝ) ^ b) :
    ‖x‖ ^ 2 = ‖y‖ ^ 2 := by
  have h : p ^ e ∣ p ^ a - p ^ b := dvd_norm_sq_sub (pow_ne_zero _ (by omega))
    hx hy hu he (by simpa using ha) (by simpa using hyb)
  rw [ha,hyb,eq_of_pow_dvd_pow_sub_pow hp hb h]

end CatLib
