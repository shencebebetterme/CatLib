/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 17:56:54 +08:00
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup

/-! # Classical Lie group coordinates

Kirillov, Example 2.5. -/

@[expose] public section

open scoped Matrix
namespace CatLib.LieTheory


/-- A unit row determines an explicit special unitary matrix of size two. -/
theorem suTwo_of_unit_row (a b : ℂ) (h : a * star a + b * star b = 1) :
    !![a, b; -star b, star a] ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
  change a * (starRingEnd ℂ) a + b * (starRingEnd ℂ) b = 1 at h
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | exact h | linear_combination h | ring
  · simpa [Matrix.det_fin_two] using h

/-- A two-by-two special unitary matrix is determined uniquely by its unit first row. -/
theorem suTwo_mem_iff {a b c d : ℂ} :
    !![a, b; c, d] ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ ↔
      c = -star b ∧ d = star a ∧ a * star a + b * star b = 1 := by
  constructor
  · intro h
    obtain ⟨hu, hdet⟩ := Matrix.mem_specialUnitaryGroup_iff.mp h
    have hprod := Matrix.mem_unitaryGroup_iff.mp hu
    have h₀ := congrFun (congrFun hprod 0) 0
    have h₁ := congrFun (congrFun hprod 1) 0
    simp [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two] at h₀ h₁
    change a * star a + b * star b = 1 at h₀
    change c * star a + d * star b = 0 at h₁
    simp [Matrix.det_fin_two] at hdet
    refine ⟨?_, ?_, h₀⟩
    · linear_combination -c * h₀ + a * h₁ - star b * hdet
    · linear_combination -d * h₀ + b * h₁ + star a * hdet
  · rintro ⟨rfl, rfl, h⟩
    exact suTwo_of_unit_row a b h

end CatLib.LieTheory
