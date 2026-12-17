/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 00:03:05 +08:00
-/
module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.Field.Basic

/-! # Proportional rows of an invertible matrix -/

@[expose] public section
namespace CatLib

/-- Rows of an invertible matrix that belong to the same line have the same index.
The vector spanning the line and either multiplier may be zero. -/
theorem eq_of_rows_on_line {I k : Type*} [Fintype I] [DecidableEq I] [Field k]
    {S : Matrix I I k} (hS : IsUnit S) {i j : I} {a b : k} {v : I → k}
    (hi : ∀ l, S i l = a * v l) (hj : ∀ l, S j l = b * v l) : i = j := by
  have proportional {m n : I} (c : k) (h : ∀ l, S m l = c * S n l) : m = n := by
    by_contra hne
    have hv : (Pi.single m (1 : k) : I → k) = (Pi.single n c : I → k) := by
      apply Matrix.vecMul_injective_of_isUnit hS
      ext l
      simpa [Matrix.single_vecMul] using h l
    simpa [Pi.single_apply, hne, Ne.symm hne] using congrFun hv m
  by_cases hb : b = 0
  · exact (proportional (m := j) (n := i) 0 (fun l => by simp [hj l, hb])).symm
  · apply proportional (a / b)
    intro l
    rw [hi, hj, ← mul_assoc, div_mul_cancel₀ _ hb]

end CatLib
