/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.FusionRing.RankTwo.RationalDimension
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.Extension
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Tactic

/-! # The dimension and twist obstructions in rank two

Numerical steps of §§2–3 of [Palcoux, rank 2](https://hexagonmath.org/2611.00641v1).
The hypotheses record the dimension divisibility and the central twist trace used in the paper.
-/

@[expose] public section

namespace CatLib.RankTwo

open Polynomial

/-- Proposition 2.1, arithmetic step. Integrality of the quotient of global dimensions
forces the tensor square to use only one of the two lifts of the nontrivial simple. -/
theorem lift_purity (a b : ℕ) (d u : ℂ)
    (hd : d ^ 2 = 1 + ((a : ℂ) - b) * d)
    (hu : u ^ 2 = 1 + ((a : ℂ) + b) * u)
    (hα : IsIntegral ℤ ((1 + d ^ 2) / (1 + u ^ 2))) :
    a = 0 ∨ b = 0 := by
  let m : ℤ := (a : ℤ) - b
  let n : ℤ := (a : ℤ) + b
  have hd' : d ^ 2 = 1 + (m : ℂ) * d := by simpa [m] using hd
  have hu' : u ^ 2 = 1 + (n : ℂ) * u := by simpa [n] using hu
  have hd0 : d ≠ 0 := by rintro rfl; simp at hd'
  have hdu : d⁻¹ = d - m := by
    field_simp
    linear_combination -hd'
  have hi := (((isIntegral_of_dimension_equation n u hu').mul
    ((isIntegral_of_dimension_equation m d hd').sub (isIntegral_algebraMap : IsIntegral ℤ (m : ℂ)))).mul hα).pow 2
  change IsIntegral ℤ ((u * (d - (m : ℂ)) * _) ^ 2) at hi
  rw [← hdu] at hi
  let q : ℚ := ((m : ℚ) ^ 2 + 4) / ((n : ℚ) ^ 2 + 4)
  have hpos : 0 < (n : ℝ) ^ 2 + 4 := by positivity
  have hden : (n : ℂ) ^ 2 + 4 ≠ 0 := by exact_mod_cast hpos.ne'
  have h1 (x : ℂ) (k : ℤ) (h : x ^ 2 = 1 + k * x) :
      (1 + x ^ 2) ^ 2 = x ^ 2 * ((k : ℂ) ^ 2 + 4) := by
    linear_combination (x ^ 2 + (k : ℂ) * x - 1) * h
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu'
  have hq : (u * d⁻¹ * ((1 + d ^ 2) / (1 + u ^ 2))) ^ 2 = (q : ℂ) := by
    push_cast [q]
    rw [mul_pow, mul_pow, inv_pow, div_pow, h1 _ _ hd', h1 _ _ hu']
    field_simp
  rw [hq] at hi
  have hqint : IsIntegral ℤ q := (isIntegral_algebraMap_iff (B := ℂ)).mp hi
  obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp hqint
  change (k : ℚ) = q at hk
  have hkq : (k : ℚ) * ((n : ℚ) ^ 2 + 4) = (m : ℚ) ^ 2 + 4 :=
    (eq_div_iff (by positivity)).mp hk
  have hkz : k * (n ^ 2 + 4) = m ^ 2 + 4 := by exact_mod_cast hkq
  have hp : 0 < n ^ 2 + 4 := by positivity
  have hkpos : 0 < k := pos_of_mul_pos_left (hkz ▸ (by positivity)) hp.le
  have hle : m ^ 2 ≤ n ^ 2 := by
    dsimp [m, n]
    nlinarith only [mul_nonneg (Int.natCast_nonneg a) (Int.natCast_nonneg b)]
  have hk1 : k = 1 := by
    nlinarith [mul_nonneg (show 0 ≤ k - 1 by omega) hp.le]
  rw [hk1, one_mul] at hkz
  dsimp [m, n] at hkz
  have hab : (a : ℤ) * b = 0 := by nlinarith only [hkz]
  exact_mod_cast mul_eq_zero.mp hab

private theorem dimensionPolynomial_irreducible (n : ℕ) (hn : n ≠ 0) : Irreducible (dimensionPolynomial ℚ n) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · have h : (dimensionPolynomial ℚ n).natDegree = 2 := by unfold dimensionPolynomial; compute_degree <;> norm_num
    simp [h]
  intro q hq
  have heq : q ^ 2 = 1 + (n : ℚ) * q := by simpa [IsRoot, dimensionPolynomial, sub_eq_zero] using hq
  exact hn (coefficient_eq_zero_of_rational_dimension n q heq)

/-- Section 3. If the central trace is a sum of two roots of unity, the coefficient
in the fusion rule is at most one. The proof sends the dimension to the positive
root inside a complex embedding and then applies the triangle inequality. -/
theorem coefficient_le_one_of_twist_trace (n : ℕ) (d θ₁ θ₂ : ℂ) (k l : ℕ)
    (hk : k ≠ 0) (hl : l ≠ 0) (h₁ : θ₁ ^ k = 1) (h₂ : θ₂ ^ l = 1)
    (hd : d ^ 2 = 1 + (n : ℂ) * d) (ht : (n : ℂ) * d ^ 2 + (θ₁ + θ₂) * d = 0) :
    n ≤ 1 := by
  by_contra! hn
  have hd0 : d ≠ 0 := by rintro rfl; simp at hd
  have he : θ₁ + θ₂ = -(n : ℂ) * d := by
    apply (mul_right_cancel₀ hd0)
    linear_combination ht
  let K := algebraicClosure ℚ ℂ
  let x : K := ⟨d, mem_algebraicClosure_iff'.mpr <|
    (isIntegral_of_dimension_equation n d (by simpa using hd)).tower_top⟩
  have hrot (z : ℂ) (r : ℕ) (hr : r ≠ 0) (hz : z ^ r = 1) : z ∈ K :=
    mem_algebraicClosure_iff'.mpr (.of_pow (Nat.pos_of_ne_zero hr) (hz ▸ isIntegral_one))
  let z₁ : K := ⟨θ₁, hrot θ₁ k hk h₁⟩
  let z₂ : K := ⟨θ₂, hrot θ₂ l hl h₂⟩
  have hm : dimensionPolynomial ℚ n = minpoly ℚ x := by
    apply minpoly.eq_of_irreducible_of_monic (dimensionPolynomial_irreducible n (by omega)) _ (dimensionPolynomial_monic _ _)
    apply Subtype.ext
    simp [dimensionPolynomial, x, hd]
  let u : ℝ := (n + Real.sqrt ((n : ℝ) ^ 2 + 4)) / 2
  have hs := Real.sq_sqrt (show 0 ≤ (n : ℝ) ^ 2 + 4 by positivity)
  have hu : u ^ 2 = 1 + (n : ℝ) * u := by dsimp [u]; nlinarith only [hs]
  have hup : 0 < u := by dsimp [u]; positivity
  have hun : (n : ℝ) < u := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hup.le]
  obtain ⟨σ, hσ⟩ := IntermediateField.exists_algHom_of_splits_of_aeval (K := ℂ)
    (fun y : K ↦ ⟨Algebra.IsIntegral.isIntegral y, IsAlgClosed.splits _⟩)
    (x := x) (y := (u : ℂ)) (by rw [← hm]; simp [dimensionPolynomial, ← Complex.ofReal_natCast, ← Complex.ofReal_pow, hu])
  have hs₁ : σ z₁ ^ k = 1 := by
    rw [← map_pow, show z₁ ^ k = 1 from Subtype.ext h₁, map_one]
  have hs₂ : σ z₂ ^ l = 1 := by
    rw [← map_pow, show z₂ ^ l = 1 from Subtype.ext h₂, map_one]
  have ht' := congrArg σ (show z₁ + z₂ = -(n : K) * x from Subtype.ext he)
  simp only [map_add, map_mul, map_neg, map_natCast, hσ] at ht'
  have hb := norm_add_le (σ z₁) (σ z₂)
  rw [ht', norm_mul, norm_neg, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hup, Complex.norm_eq_one_of_pow_eq_one hs₁ hk,
    Complex.norm_eq_one_of_pow_eq_one hs₂ hl] at hb
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [mul_lt_mul_of_pos_left hun (show 0 < (n : ℝ) by linarith),
    mul_le_mul_of_nonneg_left hn' (show 0 ≤ (n : ℝ) by positivity)]

end CatLib.RankTwo
