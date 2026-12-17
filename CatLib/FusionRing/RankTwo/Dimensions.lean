/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.FusionRing.Table.Spectral
public import CatLib.FusionRing.RankTwo.RationalDimension
public import CatLib.Models.RankTwo.Tables
import Mathlib.Tactic

/-! # Dimension restrictions in rank two

For the rule X² = 1 + nX the positive dimension of X and the global FP dimension
are computed from the coefficients. Rationality and the first dimension cutoff
can then be tested directly on the table.
-/

@[expose] public section
noncomputable section

namespace CatLib.RankTwo

open CatLib

/-- The positive root of x² = 1 + nx. -/
def simpleDimension (n : ℕ) : ℝ := (n + Real.sqrt ((n : ℝ) ^ 2 + 4)) / 2

theorem simpleDimension_sq (n : ℕ) :
    simpleDimension n ^ 2 = 1 + n * simpleDimension n := by
  have := Real.sq_sqrt (show 0 ≤ (n : ℝ) ^ 2 + 4 by positivity)
  dsimp [simpleDimension]
  nlinarith

theorem dimensionCharacter (n : ℕ) :
    (table n).DimensionCharacter ![1, simpleDimension n] := by
  constructor
  · intro i
    fin_cases i <;> simp [simpleDimension]
    positivity
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [table, Fin.sum_univ_two, ← sq, simpleDimension_sq]

/-- The two squared simple dimensions sum to 2 + n·FPdim(X). -/
theorem table_globalFPDim (n : ℕ) : (table n).globalFPDim = 2 + n * simpleDimension n := by
  simp [FusionTable.globalFPDim, Fin.sum_univ_two, (dimensionCharacter n).fpDim_eq,
    simpleDimension_sq]
  ring

theorem globalFPDim_rational_iff (n : ℕ) :
    (∃ q : ℚ, (table n).globalFPDim = q) ↔ n = 0 := by
  rw [table_globalFPDim]
  constructor
  · rintro ⟨q, eq⟩
    by_contra hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    let r := (q - 2) / (n : ℚ)
    have he : (r : ℝ) = simpleDimension n := by
      dsimp [r]
      push_cast
      apply (div_eq_iff hn').mpr
      linarith only [eq, mul_comm (n : ℝ) (simpleDimension n)]
    have hq : r ^ 2 = 1 + (n : ℚ) * r := by
      exact_mod_cast (he ▸ simpleDimension_sq n : (r : ℝ) ^ 2 = 1 + n * (r : ℝ))
    exact hn (coefficient_eq_zero_of_rational_dimension n r hq)
  · rintro rfl; exact ⟨2, by norm_num⟩

private theorem dimension_strictMono : StrictMono simpleDimension := by
  intro a b hab
  have h : (a : ℝ) < b := by exact_mod_cast hab
  have h' : (a : ℝ) ^ 2 + 4 ≤ (b : ℝ) ^ 2 + 4 := by
    gcongr
  unfold simpleDimension
  linarith [Real.sqrt_le_sqrt h']

theorem globalFPDim_strictMono : StrictMono (fun n => (table n).globalFPDim) := by
  intro a b hab
  change (table a).globalFPDim < (table b).globalFPDim
  rw [table_globalFPDim, table_globalFPDim]
  have h : (a : ℝ) < b := by exact_mod_cast hab
  have hp : 0 < simpleDimension a := by unfold simpleDimension; positivity
  have h' : simpleDimension a < simpleDimension b := dimension_strictMono hab
  exact add_lt_add_right (lt_of_lt_of_le (mul_lt_mul_of_pos_right h hp)
    (mul_le_mul_of_nonneg_left h'.le (Nat.cast_nonneg b))) _

/-- The total Frobenius–Perron dimension reaches 4 + 2√2 at coefficient two. -/
theorem globalFPDim_lt_cutoff_iff (n : ℕ) :
    (table n).globalFPDim < 4 + 2 * Real.sqrt 2 ↔ n ≤ 1 := by
  have h₂ : (table 2).globalFPDim = 4 + 2 * Real.sqrt 2 := by
    rw [table_globalFPDim, simpleDimension]
    have h : Real.sqrt 8 = 2 * Real.sqrt 2 := by
      rw [show (8 : ℝ) = 4 * 2 by norm_num, Real.sqrt_mul (by norm_num : 0 ≤ (4 : ℝ))]
      norm_num
    norm_num
    linarith
  rw [← h₂, globalFPDim_strictMono.lt_iff_lt]
  omega

end CatLib.RankTwo
