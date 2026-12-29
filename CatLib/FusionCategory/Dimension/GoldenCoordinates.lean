/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:16:41 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.GoldenRatio
public import CatLib.FusionRing.Table.Spectral

/-! # Comparing fusion coefficients over the golden ratio -/

@[expose] public section
namespace CatLib.FusionTable
open scoped goldenRatio
variable {n : ℕ} {t : FusionTable n}

/-- A multiplicative dimension vector in `ℕ + ℕφ` supplies a pair of
integer constraints on every product. Here `φ² = 1 + φ`. -/
theorem golden_coordinates (a b : Fin n → ℕ)
    (mult : ∀ i j, ((a i : ℝ) + b i * φ) * (a j + b j * φ) =
      ∑ k, (t i j k : ℝ) * (a k + b k * φ)) (i j : Fin n) :
    a i * a j + b i * b j = ∑ k, t i j k * a k ∧
    a i * b j + b i * a j + b i * b j = ∑ k, t i j k * b k := by
  apply GoldenRatio.coeff_nat
  push_cast
  have h := mult i j
  simp only [mul_add,Finset.sum_add_distrib,← mul_assoc,← Finset.sum_mul] at h
  linear_combination h - (b i : ℝ) * b j * Real.goldenRatio_sq

/-- Conversely a pair of nonnegative integral vectors satisfying the
two multiplication identities gives the Perron character when no
dimension vanishes. -/
theorem dimensionCharacter_golden (a b : Fin n → ℕ)
    (positive : ∀ i, 0 < a i + b i)
    (coeff : ∀ i j, a i * a j + b i * b j = ∑ k, t i j k * a k ∧
      a i * b j + b i * a j + b i * b j = ∑ k, t i j k * b k) :
    t.DimensionCharacter (fun i => (a i : ℝ) + b i * φ) := by
  constructor
  · intro i
    have pos : (0 : ℝ) < a i + b i := by exact_mod_cast positive i
    nlinarith [Real.one_lt_goldenRatio,show 0 ≤ (b i : ℝ) by positivity]
  intro i j
  have h := congrArg₂ (fun p q : ℕ => (p : ℝ) + q * φ) (coeff i j).1 (coeff i j).2
  push_cast at h
  simp only [mul_add,Finset.sum_add_distrib,← mul_assoc,← Finset.sum_mul]
  linear_combination h + (b i : ℝ) * b j * Real.goldenRatio_sq

end CatLib.FusionTable
