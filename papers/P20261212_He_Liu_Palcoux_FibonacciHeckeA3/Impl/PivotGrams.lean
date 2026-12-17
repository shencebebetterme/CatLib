/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.FixedVectors
public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.RankFifteenSecond

/-! # The two rank-fifteen residual pivot blocks

In Theorem 3.1 and Proposition 10.1 of *The Morita class of the Fibonacci
Hecke category of type A3*, the residual Gram matrix is
`S diag(mₖ/S₀ₖ) S* - m mᵀ`. Only the seven real twist-one columns of `60 S`
enter the product. Their source and conventions are given in
`papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.FixedVectors`.
-/

@[expose] public section
namespace CatLib.MoritaClassification
open scoped goldenRatio

/-- The residual Gram expression for a multiplicity vector supported on
the twist-one labels. The two scaled factors contribute `60² = 3600`. -/
noncomputable def residualGram (m : Fin 29 → ℕ) (i j : Fin 29) : ℝ :=
  (∑ k, scaledS i k * scaledS j k * (60 / scaledS 0 k) * m (twistOne k)) / 3600 -
    (m i : ℝ) * m j

/-- Pivots for the vector with parameters `(0,3)`. -/
def sixLabel : Fin 3 → Fin 29 := ![9,4,15]

/-- Residual Gram block of the pivot objects `R,S,T` in the rank-six case. -/
def sixGram : Fin 3 → Fin 3 → ℕ := ![![3,3,1], ![3,6,5], ![1,5,19]]

/-- Pivots for the vector with parameters `(0,1)`. -/
def eighteenLabel : Fin 5 → Fin 29 := ![11,9,4,19,15]

private noncomputable def value : (ℤ × ℤ) →+ ℝ where
  toFun x := x.1 + x.2 * φ
  map_zero' := by simp
  map_add' x y := by simp; ring

private def times (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1*y.1 + x.2*y.2, x.1*y.2 + x.2*y.1 + x.2*y.2)

private theorem value_times (x y : ℤ × ℤ) : value (times x y) = value x * value y := by
  change ((times x y).1 : ℝ) + (times x y).2 * φ =
    ((x.1 : ℝ) + x.2 * φ) * (y.1 + y.2 * φ)
  simp only [times]
  push_cast
  linear_combination -(x.2 : ℝ) * y.2 * Real.goldenRatio_sq

-- Reciprocals of the seven S₀ₖ entries, certified below.
private def weight : Fin 7 → ℤ × ℤ :=
  ![(300,480), (780,-480), (4,0), (5,0), (20,0), (15,15), (30,-15)]

private theorem value_weight (k : Fin 7) : value (weight k) = 60 / scaledS 0 k := by
  have cert : ∀ j, times (weight j) (scaledSKey 0 j) = (60,0) := by decide +kernel
  have h : value (weight k) * scaledS 0 k = 60 := by
    change value (weight k) * value (scaledSKey 0 k) = _
    rw [← value_times, cert]
    change ((60 : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * φ = 60
    norm_num
  have nz : scaledS 0 k ≠ 0 := fun e => by rw [e, mul_zero] at h; norm_num at h
  exact (eq_div_iff nz).mpr h

private def total (m : Fin 29 → ℕ) (i j : Fin 29) : ℤ × ℤ :=
  ∑ k, times (times (times (scaledSKey i k) (scaledSKey j k)) (weight k))
    ((m (twistOne k) : ℤ),0)

private theorem residualGram_eq (m : Fin 29 → ℕ) (i j : Fin 29) (g : ℕ)
    (cert : total m i j = (3600 * ((g : ℤ) + m i * m j), 0)) :
    residualGram m i j = g := by
  have coeff (n : ℕ) : value ((n : ℤ),0) = n := by
    change ((n : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * φ = n
    simp
  have eval (x : Fin 29) (k : Fin 7) : value (scaledSKey x k) = scaledS x k := rfl
  have eq := congrArg value cert
  simp only [total, map_sum, value_times, coeff, value_weight, eval] at eq
  rw [residualGram, eq]
  change (((3600 * ((g : ℤ) + m i * m j) : ℤ) : ℝ) + ((0 : ℤ) : ℝ) * φ) / 3600 -
      (m i : ℝ) * m j = g
  push_cast
  ring

/-- The three pivot rows for the exceptional rank-seven case have
the same labels as the rank-six module candidate. -/
def exceptionalGram : Fin 3 → Fin 3 → ℕ := ![![1,1,3], ![1,4,7], ![3,7,17]]

theorem exceptional_pivot_gram (i j : Fin 3) :
    residualGram (candidate 2 1) (sixLabel i) (sixLabel j) = exceptionalGram i j := by
  apply residualGram_eq
  revert i j
  decide +kernel

/-- The rank-six candidate gives the three-by-three block used by
`rankFifteen_excluded_of_pivots`. -/
theorem six_pivot_gram (i j : Fin 3) :
    residualGram (candidate 0 3) (sixLabel i) (sixLabel j) = sixGram i j := by
  apply residualGram_eq
  revert i j
  decide +kernel

/-- The rank-eighteen candidate gives the five-by-five block used by
`EighteenPivots.exists_golden_column`. -/
theorem eighteen_pivot_gram (i j : Fin 5) :
    residualGram (candidate 0 1) (eighteenLabel i) (eighteenLabel j) = eighteenGram i j := by
  apply residualGram_eq
  revert i j
  decide +kernel

/-- The two four-pivot restriction calculations of `3 and 4. -/
inductive FourPivot
  | eight | regular
deriving DecidableEq

namespace FourPivot

def m : FourPivot → Fin 29 → ℕ
  | .eight => candidate 2 0
  | .regular => candidate 0 0

def label : FourPivot → Fin 4 → Fin 29
  | .eight => ![11,9,15,19]
  | .regular => ![11,9,19,15]

def gram : FourPivot → Fin 4 → Fin 4 → ℕ
  | .eight => ![![1,0,3,4], ![0,4,6,3], ![3,6,21,18], ![4,3,18,25]]
  | .regular => ![![3,0,4,1], ![0,6,1,10], ![4,1,27,14], ![1,10,14,31]]

theorem pivot_gram (d : FourPivot) (i j : Fin 4) :
    residualGram d.m (d.label i) (d.label j) = d.gram i j := by
  apply residualGram_eq
  cases d <;> revert i j <;> decide +kernel

end FourPivot
end CatLib.MoritaClassification
