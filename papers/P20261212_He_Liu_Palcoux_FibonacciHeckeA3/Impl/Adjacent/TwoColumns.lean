/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 23:39:41 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Adjacent.CrossGram
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # Two-row mixed Gram matrices near the minimum sum of squares

Change coordinates from (a,b) to (a,b−a). When the total squared
length exceeds the width by at most two, every nonzero column lies
in a small square. The root count is a linear combination of the
three Gram entries and the width.
-/

@[expose] public section
namespace CatLib.MoritaClassification.Actions.Model
open Matrix IntegralGram
open scoped Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

private theorem two_rows {J : Type*} [Fintype J] (F : Matrix (Fin 2) J ℤ)
    (nn : ∀ i j, 0 ≤ F i j) (dom : ∀ j, ∃ i, F i j ≠ 0)
    (tight : (F * Fᵀ) 0 0 + ((F * Fᵀ) 1 1 - 2 * (F * Fᵀ) 0 1 + (F * Fᵀ) 0 0)
      ≤ Fintype.card J + (2 : ℤ)) :
    2 * (Nat.card {j // IsUnitColumn F 0 j} : ℤ) =
      3 * (F * Fᵀ) 0 0 + (F * Fᵀ) 1 1 - 3 * (F * Fᵀ) 0 1 - Fintype.card J := by
  let cost (j : J) := F 0 j ^ 2 + (F 1 j - F 0 j) ^ 2 - 1
  have nz (j) : F 0 j ≠ 0 ∨ F 1 j ≠ 0 := by
    obtain ⟨i, hi⟩ := dom j
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  have pos (j) : 0 ≤ cost j := by
    dsimp [cost]
    by_cases h : F 0 j = 0
    · rw [h]
      have := (nz j).resolve_left (not_not.mpr h)
      have := nn 1 j
      nlinarith [show 1 ≤ F 1 j by omega]
    · have := nn 0 j
      nlinarith [show 1 ≤ F 0 j by omega, sq_nonneg (F 1 j - F 0 j)]
  have small : ∑ j, cost j ≤ 2 := by
    have eq : ∑ j, cost j = (F * Fᵀ) 0 0 +
        ((F * Fᵀ) 1 1 - 2 * (F * Fᵀ) 0 1 + (F * Fᵀ) 0 0) - Fintype.card J := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply,
        show (Fintype.card J : ℤ) = ∑ _ : J, (1 : ℤ) by simp]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      unfold cost
      ring
    omega
  have each (j) : 2 * (if IsUnitColumn F 0 j then (1 : ℤ) else 0) =
      3 * (F 0 j * F 0 j) + F 1 j * F 1 j - 3 * (F 0 j * F 1 j) - 1 := by
    have le := (Finset.single_le_sum (f := cost) (fun j _ => pos j) (Finset.mem_univ j)).trans small
    dsimp [cost] at le
    have a : F 0 j ≤ 1 := by nlinarith [sq_nonneg (F 1 j - F 0 j)]
    have b : F 1 j ≤ F 0 j + 1 := by nlinarith [sq_nonneg (F 0 j)]
    have iff : IsUnitColumn F 0 j ↔ F 0 j = 1 ∧ F 1 j = 0 := by
      simp [IsUnitColumn, Fin.forall_fin_two]
    rw [iff]
    have := nn 0 j
    have := nn 1 j
    rcases show (F 0 j = 0 ∧ F 1 j = 1) ∨ (F 0 j = 1 ∧ F 1 j = 0) ∨
        (F 0 j = 1 ∧ F 1 j = 1) ∨ (F 0 j = 1 ∧ F 1 j = 2) by
          have := nz j
          omega with h | h | h | h <;> norm_num [h.1, h.2]
  have eq := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => each j)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at eq
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simpa [Matrix.mul_apply] using eq

/-- At width six the rank-eight sources have exactly one map to a
rank-two algebra. At width four the rank-sixteen sources have none. -/
theorem two_count (r : Model) (src : r.rank = 8 ∨ r.rank = 16)
    (F : Matrix (Fin 2) (Fin (if r.rank = 8 then 6 else 4)) ℤ)
    (nn : ∀ i j, 0 ≤ F i j) (gram : F * Fᵀ = r.crossGram .r2)
    (dom : ∀ j, ∃ i, F i j ≠ 0) :
    Nat.card {j // IsUnitColumn F 0 j} = if r.rank = 8 then 1 else 0 := by
  have eq := two_rows F nn dom (by
    rw [gram, Fintype.card_fin]
    revert src
    clear gram dom nn F
    cases r <;> decide +kernel)
  rw [gram, Fintype.card_fin] at eq
  have data : 3 * r.crossGram .r2 (0 : Fin 2) (0 : Fin 2) + r.crossGram .r2 (1 : Fin 2) (1 : Fin 2) - 3 * r.crossGram .r2 (0 : Fin 2) (1 : Fin 2) -
      (↑(if r.rank = 8 then 6 else 4 : ℕ) : ℤ) = if r.rank = 8 then (2 : ℤ) else 0 := by
    revert src
    clear eq gram dom nn F
    cases r <;> decide +kernel
  rw [data] at eq
  split <;> split at eq <;> omega

end CatLib.MoritaClassification.Actions.Model
