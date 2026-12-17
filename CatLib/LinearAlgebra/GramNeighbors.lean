/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 23:39:54 +08:00
-/
module

public import CatLib.LinearAlgebra.GramColumns
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Linarith

/-! # Counting unit columns from a row and its neighbors

A nonnegative integral row of squared norm at most three has only zero
and one entries. If all its nonorthogonal neighbors agree, removing the
coordinates it shares with one such neighbor leaves exactly the unit
columns. An isolated row can be paired with any other row.
-/

@[expose] public section
namespace CatLib.IntegralGram
open Matrix

/-- Count copies of the standard basis vector at `r` from two Gram
entries. The last condition tests equality of the neighboring rows with
row `p` by the squared norm of their difference. -/
theorem unitColumn_count_of_neighbors {I J : Type*} [DecidableEq I] [Fintype J]
    (F : Matrix I J ℤ) (G : Matrix I I ℤ) (r p : I)
    (pos : ∀ i j, 0 ≤ F i j) (gram : F * Fᵀ = G) (ne : p ≠ r)
    (norm : G r r ≤ 3) (meet : G r p ≤ 1)
    (neighbors : ∀ i, i = r ∨ G r i = 0 ∨
      G i i - G p i - (G i p - G p p) = 0) :
    Nat.card {j // IsUnitColumn F r j} = (G r r - G r p).toNat := by
  classical
  have pair (i k) : F i ⬝ᵥ F k = G i k := congrArg (fun M => M i k) gram
  have entry (i j) : F r j * F i j ≤ G r i :=
    (Finset.single_le_sum (f := fun k => F r k * F i k)
      (fun k _ => mul_nonneg (pos _ k) (pos _ k)) (Finset.mem_univ j)).trans_eq (pair r i)
  have indicator (j) : (if IsUnitColumn F r j then (1 : ℤ) else 0) =
      F r j * F r j - F r j * F p j := by
    split
    · rename_i unit
      simp [unit r, unit p, ne]
    rename_i no
    by_cases zero : F r j = 0
    · simp [zero]
    have one : F r j = 1 := by
      have : 1 ≤ F r j := by have := pos r j; omega
      nlinarith [(entry r j).trans norm]
    have nz : F p j ≠ 0 := by
      intro z
      apply no
      intro i
      split
      · subst i; exact one
      rename_i diff
      rcases neighbors i with h | h | h
      · exact (diff h).elim
      · have le := (entry i j).trans_eq h
        rw [one, one_mul] at le
        exact le.antisymm (pos i j)
      · have eq : F i - F p = 0 := by
          apply dotProduct_self_eq_zero.mp
          simp only [sub_dotProduct, dotProduct_sub, pair]
          exact h
        rw [sub_eq_zero.mp eq, z]
    have le := (entry p j).trans meet
    rw [one, one_mul] at le
    rw [one, one_mul, one_mul]
    have := pos p j
    omega
  have count : (Nat.card {j // IsUnitColumn F r j} : ℤ) = G r r - G r p := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.sum_boole]
    simp only [indicator, Finset.sum_sub_distrib]
    exact congrArg₂ (· - ·) (pair r r) (pair r p)
  omega

end CatLib.IntegralGram
