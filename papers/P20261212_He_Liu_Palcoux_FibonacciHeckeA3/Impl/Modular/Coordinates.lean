/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Modular.Moments
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Modular.Delta

/-! # Integral differences of columns

The two differences used in the moment argument are scaled by
`15 / (2φ - 1)`. This scaling makes the vacuum difference integral
and gives squared norm `90` for both vectors.
-/

@[expose] public section
noncomputable section
namespace CatLib.MoritaClassification
open CategoryTheory MonoidalCategory FusionCenter Matrix
open scoped goldenRatio Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
namespace Modular

local notation "rt5" => (2 * (φ : ℂ) - 1)

/-- The vacuum difference `15(S₀-S₁)/√5`. -/
def vac : Label → ℤ :=
  ![-2,2,0,0,0,0,0,0,0,-1,1,-1,1,-1,1,3,3,3,3,2,2,2,2,2,2,2,2,2,2]

/-- Expected difference `15(S₉-S₁₀)/√5`. -/
def goal : Label → ℤ :=
  ![-1,1,0,0,0,0,0,0,0,-2,2,1,-1,1,-1,3,3,3,3,-2,-2,-2,-2,-2,-2,-2,-2,-2,-2]

theorem rne : rt5 ≠ 0 := by
  have h : (φ : ℂ)^2 = φ + 1 := by exact_mod_cast Real.goldenRatio_sq
  have e : rt5^2 = 5 := by linear_combination 4 * h
  intro z
  rw [z] at e
  norm_num at e

theorem diff_value (j k : Fin 7) (u : Label → ℤ)
    (keys : ∀ i, (scaledSKey i j).1 - (scaledSKey i k).1 = -4 * u i ∧
      (scaledSKey i j).2 - (scaledSKey i k).2 = 8 * u i) (i : Label) :
    col j i - col k i = 4 * rt5 * u i := by
  have g := congrArg (Int.cast (R := ℂ)) (keys i).1
  have h := congrArg (Int.cast (R := ℂ)) (keys i).2
  rw [col_eq,col_eq]
  simp only [Int.cast_sub,Int.cast_mul,Int.cast_neg,Int.cast_ofNat] at g h
  linear_combination g + (φ : ℂ) * h

theorem diff_vac : ∀ i, col 0 i - col 1 i = 4 * rt5 * vac i :=
  diff_value 0 1 vac (by decide +kernel)

theorem diff_goal : ∀ i, col 5 i - col 6 i = 4 * rt5 * goal i :=
  diff_value 5 6 goal (by decide +kernel)

namespace Datum
variable (a : Datum)

theorem scaled_vac (i : Label) :
    (15 / rt5) * (a.S i 0 - a.S i 1) = (vac i : ℂ) := by
  have e : 60 * a.S i 1 = col 1 i := a.column1 i
  apply mul_right_cancel₀ rne
  rw [mul_right_comm,div_mul_cancel₀ _ rne]
  linear_combination (a.vacuum i - e + diff_vac i) / 4

theorem root_entry (j : Fin 7) (hj : a.Column j) (i : Label) (hi : i = twistOne j)
    (pair : scaledSKey 9 j = scaledSKey i 5 ∧ scaledSKey 10 j = scaledSKey i 6) :
    a.delta i = (goal i : ℂ) := by
  have u : 60 * a.S i 9 = col 5 i := by
    rw [a.symm,hi,hj,col_eq,col_eq,pair.1,hi]
  have w : 60 * a.S i 10 = col 6 i := by
    rw [a.symm,hi,hj,col_eq,col_eq,pair.2,hi]
  apply mul_right_cancel₀ rne
  rw [a.delta_mul]
  linear_combination (u-w+diff_goal i)/4

theorem root_entries (h2 : a.Column 2) (h3 : a.Column 3) (h4 : a.Column 4) :
    a.delta 0 = -1 ∧ a.delta 1 = 1 ∧ a.delta 2 = 0 ∧ a.delta 3 = 0 ∧ a.delta 4 = 0 := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa [goal] using a.root_entry 0 a.column0 0 rfl (by decide)
  · simpa [goal] using a.root_entry 1 a.column1 1 rfl (by decide)
  · simpa [goal] using a.root_entry 2 h2 2 rfl (by decide)
  · simpa [goal] using a.root_entry 3 h3 3 rfl (by decide)
  · simpa [goal] using a.root_entry 4 h4 4 rfl (by decide)

theorem delta_ten (sm : ∀ i, 60 * (a.S i 9 + a.S i 10) = col 5 i + col 6 i) :
    a.delta 10 = -a.delta 9 := by
  have v : col 5 9 + col 6 9 = col 5 10 + col 6 10 := by
    rw [add_comm]
    rfl
  have e := (sm 9).trans (v.trans (sm 10).symm)
  rw [a.symm 10 9] at e
  apply mul_right_cancel₀ rne
  rw [neg_mul,a.delta_mul,a.delta_mul,a.symm 10 9]
  linear_combination e/4

theorem last_columns (sm : ∀ i, 60 * (a.S i 9 + a.S i 10) = col 5 i + col 6 i)
    (eq : ∀ i, a.delta i = (goal i : ℂ)) : a.Column 5 ∧ a.Column 6 := by
  have dif (i) : 60 * (a.S i 9 - a.S i 10) = col 5 i - col 6 i := by
    have e := a.delta_mul i
    rw [eq] at e
    linear_combination -(diff_goal i) - 4*e
  constructor
  · intro i
    change 60 * a.S i 9 = _
    linear_combination (sm i + dif i)/2
  · intro i
    change 60 * a.S i 10 = _
    linear_combination (sm i - dif i)/2

end Datum
end Modular
end CatLib.MoritaClassification
