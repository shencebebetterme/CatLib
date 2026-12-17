/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 20:21:35 +08:00
-/
module

public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace

/-! # Detecting algebraic integers by bounds on powers

For each finite place of a number field it suffices to bound a cofinal set of
powers, and the bound may depend on the place. In particular one can use
even powers, as in the diagonal tensor argument of *Frobenius divisibility
for fusion categories and their module categories* (Hexagon 2612.01644v2).
-/

public section

namespace CatLib.Frobenius

open NumberField

variable {K : Type*} [Field K] [NumberField K]

/-- The ring of integers is the intersection of the closed unit balls at finite places. -/
theorem isIntegral_iff_finitePlace_le_one (x : K) :
    IsIntegral ℤ x ↔ ∀ v : FinitePlace K, v x ≤ 1 := by
  constructor
  · intro hx v
    rw [← FinitePlace.norm_embedding_eq]
    exact FinitePlace.norm_le_one K v.maximalIdeal (⟨x, hx⟩ : 𝓞 K)
  · intro h
    have hmem : x ∈ (algebraMap (𝓞 K) K).range := by
      apply IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
      intro p
      specialize h (FinitePlace.mk p)
      rw [FinitePlace.mk_apply, FinitePlace.norm_embedding'] at h
      apply (WithZeroMulInt.toNNReal_le_one_iff
        (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal p)).mp
      exact_mod_cast h
    obtain ⟨y, rfl⟩ := hmem
    exact y.isIntegral_coe

/-- A bound on arbitrarily high powers forces the finite-place absolute value to be
at most one. Both the bound and the exponents may vary with the place. -/
theorem isIntegral_of_bounded_cofinal_powers (x : K)
    (h : ∀ v : FinitePlace K, ∃ C : ℝ, ∀ n : ℕ, ∃ m ≥ n, v (x ^ m) ≤ C) :
    IsIntegral ℤ x := by
  apply (isIntegral_iff_finitePlace_le_one x).mpr
  intro v
  by_contra! hv
  obtain ⟨C, hC⟩ := h v
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C hv
  obtain ⟨m, hnm, hm⟩ := hC n
  rw [map_pow] at hm
  exact hn.not_ge ((pow_le_pow_right₀ hv.le hnm).trans hm)

/-- For a scaled flip the even powers are scalar. Finite-place bounds on
these scalars imply integrality of the original scale. -/
theorem isIntegral_of_bounded_even_powers (x : K)
    (h : ∀ v : FinitePlace K, ∃ C : ℝ, ∀ n : ℕ, v (x ^ (2 * n)) ≤ C) :
    IsIntegral ℤ x := by
  apply isIntegral_of_bounded_cofinal_powers
  intro v
  obtain ⟨C, hC⟩ := h v
  exact ⟨C, fun n ↦ ⟨2 * n, by omega, hC n⟩⟩

/-- A fixed nonzero factor can be absorbed into the local bound. -/
theorem isIntegral_of_bounded_mul_powers (x a : K) (ha : a ≠ 0)
    (h : ∀ v : FinitePlace K, ∃ C : ℝ, ∀ n : ℕ, 0 < n → v (a * x ^ n) ≤ C) :
    IsIntegral ℤ x := by
  apply isIntegral_of_bounded_cofinal_powers
  intro v
  obtain ⟨C, hC⟩ := h v
  refine ⟨C / v a, fun n ↦ ⟨n + 1, Nat.le_succ _, ?_⟩⟩
  rw [le_div_iff₀ (FinitePlace.pos_iff.mpr ha), mul_comm, ← map_mul]
  exact hC _ (Nat.succ_pos n)

open IntermediateField

variable {F : Type*} [Field F] [CharZero F]

/-- Tensor-power amplification. A single positive integer clearing the
denominators of all positive powers of `x` already implies integrality of `x`.
Algebraicity follows from the first power. -/
theorem isIntegral_of_integral_natCast_mul_pow (x : F) (a : ℕ) (ha : 0 < a)
    (h : ∀ n : ℕ, 0 < n → IsIntegral ℤ ((a : F) * x ^ n)) : IsIntegral ℤ x := by
  have h1 : IsIntegral ℤ ((a : F) * x) := by simpa using h 1 one_pos
  have hx : IsAlgebraic ℚ x := IsAlgebraic.of_mul
    (mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.mpr ha.ne'))
    (isAlgebraic_natCast a) (h1.tower_top (A := ℚ)).isAlgebraic
  let := adjoin.finiteDimensional hx.isIntegral
  let : NumberField ℚ⟮x⟯ := {}
  suffices IsIntegral ℤ (AdjoinSimple.gen ℚ x) from
    (isIntegral_algebraMap_iff (B := F)).mpr this
  apply isIntegral_of_bounded_mul_powers _ (a : ℚ⟮x⟯) (Nat.cast_ne_zero.mpr ha.ne')
  intro v
  refine ⟨1, fun n hn ↦ ?_⟩
  apply (isIntegral_iff_finitePlace_le_one _).mp _ v
  apply (isIntegral_algebraMap_iff (B := F)).mp
  rw [map_mul, map_pow, map_natCast]
  exact h n hn

/-- The factor arising from squaring the doubled global dimension in the
sphericalization argument can be removed by taking all tensor powers. -/
theorem isIntegral_of_integral_four_mul_pow (x : F)
    (h : ∀ n : ℕ, 0 < n → IsIntegral ℤ ((4 : F) * x ^ n)) : IsIntegral ℤ x := by
  apply isIntegral_of_integral_natCast_mul_pow x 4 (by decide)
  simpa using h

end CatLib.Frobenius
