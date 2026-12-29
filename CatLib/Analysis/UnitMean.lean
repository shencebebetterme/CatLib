/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:27:09 +08:00
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

/-! # The arithmetic and geometric means at one

The log inequality detects equality even if the finite set is empty.
These versions avoid taking roots of products when studying algebraic
integers of positive integral norm.
-/

@[expose] public section
namespace CatLib
open Finset

theorem card_le_sum_of_one_le_prod {J : Type*} (s : Finset J) (v : J → ℝ)
    (pos : ∀ j ∈ s, 0 < v j) (one : 1 ≤ ∏ j ∈ s, v j) :
    (s.card : ℝ) ≤ ∑ j ∈ s, v j ∧
      ((s.card : ℝ) = ∑ j ∈ s, v j → ∀ j ∈ s, v j = 1) := by
  have lo := Real.log_nonneg one
  rw [Real.log_prod (fun j hj => (pos j hj).ne')] at lo
  have le (j) (hj : j ∈ s) : Real.log (v j) ≤ v j - 1 :=
    Real.log_le_sub_one_of_pos (pos j hj)
  have hi := sum_le_sum le
  have diff : ∑ j ∈ s, (v j - 1) = ∑ j ∈ s, v j - s.card := by
    simp [sum_sub_distrib]
  refine ⟨by linarith,?_⟩
  intro h j hj
  by_contra ne
  have eq := (sum_eq_sum_iff_of_le le).mp (by linarith) j hj
  exact (Real.log_lt_sub_one_of_pos (pos j hj) ne).ne eq

theorem prod_le_one_of_sum_eq_card {J : Type*} [Fintype J] (v : J → ℝ)
    (pos : ∀ i, 0 < v i) (sum : ∑ i, v i = Fintype.card J) :
    (∏ i, v i) ≤ 1 ∧ ((∏ i, v i) = 1 → ∀ i, v i = 1) := by
  have same (h : 1 ≤ ∏ i, v i) : ∀ i, v i = 1 := fun i =>
    (card_le_sum_of_one_le_prod univ v (fun j _ => pos j) h).2
      (by rw [card_univ,sum]) i (mem_univ _)
  refine ⟨?_,fun h => same h.ge⟩
  by_contra! h
  simp [same h.le] at h

end CatLib
