/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 23:40:04 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Adjacent.CrossGram
import Mathlib.Tactic.Linarith

/-! # The rank-ten profile cannot supply a unit column at ranks two and four

At rank two the integral form `3*a² - 3*a*b + b²` takes the value one
or at least three on nonzero columns. Its total is eight. A unit column
would leave five for the other four columns, which is impossible.
At rank four the obstruction comes from the squared norm of a single
combination of rows, independent of the width of the factor.
-/

@[expose] public section
namespace CatLib.MoritaClassification.Actions.Model
open Matrix IntegralGram
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

private def cost (a b : ℤ) : ℤ := 3 * (a * a) - 3 * (a * b) + b * b

private theorem cost_gap (a b : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) (ne : a ≠ 0 ∨ b ≠ 0) :
    cost a b = 1 ∨ 3 ≤ cost a b := by
  unfold cost
  by_cases big : 2 ≤ a
  · right
    nlinarith [sq_nonneg (3 * a - 2 * b)]
  rcases (show a = 0 ∨ a = 1 by omega) with rfl|rfl
  · rcases (show b = 1 ∨ 2 ≤ b by omega) with rfl|h
    · left; decide
    · right; nlinarith
  · rcases (show b = 0 ∨ b = 1 ∨ b = 2 ∨ 3 ≤ b by omega) with rfl|rfl|rfl|h
    · right; decide
    · left; decide
    · left; decide
    · right; nlinarith

private theorem no_ten_two (F : Matrix (Fin 2) (Fin 5) ℤ)
    (pos : ∀ i j, 0 ≤ F i j) (gram : F * Fᵀ = r10.crossGram r2)
    (dom : ∀ j, ∃ i, F i j ≠ 0) : ¬ ∃ j, IsUnitColumn F r2.root j := by
  rintro ⟨j, unit⟩
  have total : ∑ l, cost (F 0 l) (F 1 l) = 8 := by
    simp only [cost, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change 3 * (F * Fᵀ) 0 0 - 3 * (F * Fᵀ) 0 1 + (F * Fᵀ) 1 1 = 8
    rw [gram]
    decide +kernel
  let excess (l : Fin 5) := cost (F 0 l) (F 1 l) - (if l = j then 2 else 0) - 1
  have gap (l : Fin 5) : excess l = 0 ∨ 2 ≤ excess l := by
    unfold excess
    by_cases eq : l = j
    · subst l
      left
      rw [unit, unit, ite_eq_left rfl]
      rfl
    rw [ite_eq_right eq]
    have ne : F 0 l ≠ 0 ∨ F 1 l ≠ 0 := by
      obtain ⟨i, hi⟩ := dom l
      rcases (show ∀ i : Fin 2, i = 0 ∨ i = 1 by decide) i with rfl|rfl
      · exact Or.inl hi
      · exact Or.inr hi
    have := cost_gap _ _ (pos 0 l) (pos 1 l) ne
    omega
  have one : ∑ l, excess l = 1 := by
    simp [excess, Finset.sum_sub_distrib, total]
  obtain ⟨l, hl, nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero (one.trans_ne one_ne_zero)
  have le := Finset.single_le_sum (f := excess)
    (fun i _ => by have := gap i; omega) hl
  have := gap l
  omega

/-- At rank four `5 * F 0 - 3 * F 2` has squared norm 22, while its
entry at a unit column would contribute 25. -/
theorem no_ten_four {J : Type*} [Fintype J] (F : Matrix (Fin 4) J ℤ)
    (gram : F * Fᵀ = r10.crossGram r4) : ¬ ∃ j, IsUnitColumn F r4.root j := by
  rintro ⟨j, unit⟩
  let q (l : J) := 25 * (F 0 l * F 0 l) - 30 * (F 0 l * F 2 l) + 9 * (F 2 l * F 2 l)
  have total : ∑ l, q l = 22 := by
    simp only [q, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change 25 * (F * Fᵀ) 0 0 - 30 * (F * Fᵀ) 0 2 + 9 * (F * Fᵀ) 2 2 = 22
    rw [gram]
    decide +kernel
  have nonneg (l : J) : 0 ≤ q l := by
    unfold q
    nlinarith only [sq_nonneg (5 * F 0 l - 3 * F 2 l)]
  have le := (Finset.single_le_sum (f := q) (fun i _ => nonneg i)
    (Finset.mem_univ j)).trans_eq total
  have value : q j = 25 := by unfold q; rw [unit, unit]; rfl
  omega

/-- The mixed Gram for the rank-ten carrier acting on either small
module has no unit column at the minimum, at the specified widths. -/
theorem no_ten_small (s : Model) (small : s = .r2 ∨ s = .r4)
    (F : Matrix (Fin s.rank) (Fin (if s = .r2 then 5 else 6)) ℤ)
    (pos : ∀ i j, 0 ≤ F i j) (gram : F * Fᵀ = r10.crossGram s)
    (dom : ∀ j, ∃ i, F i j ≠ 0) : ¬ ∃ j, IsUnitColumn F s.root j := by
  rcases small with rfl|rfl
  · exact no_ten_two F pos gram dom
  · exact no_ten_four F gram

end CatLib.MoritaClassification.Actions.Model
