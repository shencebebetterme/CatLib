/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.FusionRing.Table.Spectral
public import CatLib.Models.RankFour.Catalog

/-! # Sharp global dimension bound on the rank-four catalogue -/

@[expose] public section

namespace CatLib.RankFour.Model

/-- Positive weights certifying the bound 44 for every row other than the extremal
near-group ring. Constant weights suffice except for the Haagerup and adjoint E₈ rows. -/
private def weight : Model → Fin 4 → ℕ
  | .haagerupH1 => ![1,1,2,2]
  | .adjointE8  => ![1,1,2,1]
  | _ => fun _ => 1

set_option maxRecDepth 20000 in
private theorem column_certificate (m : Model) (hm : m ≠ .nearGroupC3Six) :
    (∀ k, 0 < weight m k) ∧ (∀ k, m.table.weightedColumn (weight m) k ≤ 44 * weight m k) := by
  cases m <;> first | contradiction | decide +kernel

/-- The positive dimensions of `1, ρ, g, g²` for the extremal near-group ring. -/
noncomputable def extremalDimensions : Fin 4 → ℝ := ![1, 3+2*Real.sqrt 3, 1, 1]

theorem extremal_character : nearGroupC3Six.table.DimensionCharacter extremalDimensions := by
  constructor
  · intro i
    fin_cases i <;> norm_num [extremalDimensions, Matrix.cons_val]
    positivity
  · intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [extremalDimensions, table, dualPairTable, Fin.sum_univ_four, Matrix.cons_val]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

/-- The value at the extremal model, including existence of its positive dimension character. -/
theorem extremal_global_dimension :
    ∑ i, extremalDimensions i ^ 2 = 24 + 12 * Real.sqrt 3 := by
  norm_num [Fin.sum_univ_four, extremalDimensions, Matrix.cons_val]
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]

/-- The global squared dimension of any positive character on a listed table
is at most `24+12√3`. Equality singles out exactly the near-group row of parameter six. -/
theorem global_dimension_bound (m : Model) (d : Fin 4 → ℝ) (h : m.table.DimensionCharacter d) :
    (∑ i, d i ^ 2) ≤ 24 + 12 * Real.sqrt 3 ∧
      ((∑ i, d i ^ 2) = 24 + 12 * Real.sqrt 3 ↔ m = .nearGroupC3Six) := by
  by_cases hm : m = .nearGroupC3Six
  · subst m
    rw [h.unique extremal_character, extremal_global_dimension]
    simp
  · obtain ⟨hw,hB⟩ := column_certificate m hm
    have bound := h.global_le (weight m) 44 hw hB
    norm_num at bound
    have lower : (5 : ℝ)/3 < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
    have strict : (∑ i, d i ^ 2) < 24 + 12 * Real.sqrt 3 := by linarith
    exact ⟨strict.le, iff_of_false strict.ne hm⟩

/-- Positive character on the `2D2` even part. -/
private noncomputable def twoDtwoDims : Fin 4 → ℝ := ![1, 1, 2+Real.sqrt 5, 2+Real.sqrt 5]

private theorem twoDtwo_character : evenPart2D2.table.DimensionCharacter twoDtwoDims := by
  constructor
  · intro i
    fin_cases i <;> norm_num [twoDtwoDims, Matrix.cons_val] <;> positivity
  · intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [table, selfDualTable, twoDtwoDims, Fin.sum_univ_four, Matrix.cons_val] <;>
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]

/-- Global Frobenius–Perron dimension of the 2D2 even part. -/
theorem twoDTwo_globalFPDim : evenPart2D2.table.globalFPDim = 20 + 8 * Real.sqrt 5 := by
  rw [twoDtwo_character.globalFPDim_eq]
  norm_num [twoDtwoDims,Fin.sum_univ_four,Matrix.cons_val]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

/-- Positive character on the Haagerup even part. -/
noncomputable def haagerupDims : Fin 4 → ℝ :=
  ![1, (1+Real.sqrt 13)/2, (3+Real.sqrt 13)/2, (5+Real.sqrt 13)/2]

theorem haagerup_character : haagerupH1.table.DimensionCharacter haagerupDims := by
  constructor
  · intro i
    fin_cases i <;> norm_num [haagerupDims, Matrix.cons_val] <;> positivity
  · intro i j
    fin_cases i <;> fin_cases j <;>
      norm_num [table, selfDualTable, haagerupDims, Fin.sum_univ_four, Matrix.cons_val] <;>
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 13)]

private theorem spectral_bound_of_character {m : Model} {d : Fin 4 → ℝ}
    (h : m.table.DimensionCharacter d) :
    m.table.globalFPDim ≤ 24+12*Real.sqrt 3 ∧
      (m.table.globalFPDim = 24+12*Real.sqrt 3 ↔ m = .nearGroupC3Six) := by
  simpa only [FusionTable.globalFPDim, h.fpDim_eq] using global_dimension_bound m d h

private def rowWeights : Model → Fin 4 → ℕ
  | .adjointE8 => ![1,1,3,2]
  | _ => fun _ => 1

set_option maxRecDepth 20000 in
private theorem row_certificate (m : Model) (h₁ : m ≠ .nearGroupC3Six)
    (h₂ : m ≠ .evenPart2D2) (h₃ : m ≠ .haagerupH1) :
    let w := rowWeights m
    let b := m.table.rowBound w
    (∀ k, 0 < w k) ∧
      (∑ i, b i ^ 2) ≤ 44 := by
  cases m <;> first | contradiction | decide +kernel

/-- The global FP dimension (the sum of the squared spectral radii) satisfies
the sharp paper bound on the fifteen tables without a dimension-character hypothesis. -/
theorem spectral_dimension_bound (m : Model) :
    m.table.globalFPDim ≤ 24+12*Real.sqrt 3 ∧
      (m.table.globalFPDim = 24+12*Real.sqrt 3 ↔ m = .nearGroupC3Six) := by
  by_cases h₁ : m = .nearGroupC3Six
  · subst m
    exact spectral_bound_of_character extremal_character
  by_cases h₂ : m = .evenPart2D2
  · subst m
    exact spectral_bound_of_character twoDtwo_character
  by_cases h₃ : m = .haagerupH1
  · subst m
    exact spectral_bound_of_character haagerup_character
  obtain ⟨hw,h44⟩ := row_certificate m h₁ h₂ h₃
  have high := m.table.globalFPDim_le_sum_rowBound_sq _ hw
  have h : m.table.globalFPDim ≤ 44 := high.trans (by exact_mod_cast h44)
  have lower : (5 : ℝ)/3 < Real.sqrt 3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have strict : m.table.globalFPDim < 24+12*Real.sqrt 3 := by linarith
  exact ⟨strict.le, iff_of_false strict.ne h₁⟩

end CatLib.RankFour.Model
