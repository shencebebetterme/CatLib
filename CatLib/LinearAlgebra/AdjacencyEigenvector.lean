/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 18:43:22 +08:00
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Order
import Mathlib.Tactic.Linarith

/-! # Positive eigenvectors of a connected finite graph

A rooted spanning tree suffices for the maximum principle. Other edges
can be directed, and loops are allowed.
-/

@[expose] public section
namespace CatLib
open Finset

variable {I : Type*} [Fintype I] (N : I → Finset I)
    (u : I) (depth : I → ℕ)
    (tree : ∀ i, i ≠ u → ∃ j, j ∈ N i ∧ i ∈ N j ∧ depth j < depth i)

include tree in
private theorem adjacency_unique_of_le {f g : I → ℝ} {r s : ℝ}
    (pf : ∀ i, 0 < f i) (pg : ∀ i, 0 < g i)
    (ef : ∀ i, ∑ j ∈ N i, f j = r * f i)
    (eg : ∀ i, ∑ j ∈ N i, g j = s * g i)
    (fu : f u = 1) (gu : g u = 1) (le : s ≤ r) : f = g := by
  obtain ⟨v,_,hv⟩ := exists_max_image univ (fun i => f i / g i) ⟨u, mem_univ _⟩
  let P i := f i * g v = f v * g i
  have b (i) : f i * g v ≤ f v * g i :=
    (div_le_div_iff₀ (pg i) (pg v)).mp (hv i (mem_univ i))
  have step (i j) (h : j ∈ N i) (hi : P i) : P j := by
    by_contra hj
    have lt : ∑ k ∈ N i, f k * g v < ∑ k ∈ N i, f v * g k :=
      sum_lt_sum (fun k _ => b k) ⟨j,h,lt_of_le_of_ne (b j) hj⟩
    rw [← sum_mul, ← mul_sum, ef, eg] at lt
    unfold P at hi
    linarith [congrArg (r * ·) hi, mul_le_mul_of_nonneg_left le (mul_pos (pf v) (pg i)).le]
  have equiv (i) : P i ↔ P u := by
    induction i using (measure depth).wf.induction with
    | h i ih =>
      by_cases h : i = u
      · rw [h]
      obtain ⟨j,hij,hji,lt⟩ := tree i h
      exact Iff.trans ⟨step i j hij,step j i hji⟩ (ih j lt)
  have e := (equiv v).mp rfl
  unfold P at e
  rw [fu, gu, one_mul, mul_one] at e
  funext i
  apply mul_right_cancel₀ (pg v).ne'
  rw [(equiv i).mpr ((equiv v).mp rfl) |>.trans (congrArg (· * g i) e.symm), mul_comm]

include tree in
/-- Two positive adjacency eigenvectors with value one at the root
coincide, even if their eigenvalues have not been identified yet. -/
theorem adjacency_eigenvector_unique {f g : I → ℝ} {r s : ℝ}
    (pf : ∀ i, 0 < f i) (pg : ∀ i, 0 < g i)
    (ef : ∀ i, ∑ j ∈ N i, f j = r * f i)
    (eg : ∀ i, ∑ j ∈ N i, g j = s * g i)
    (fu : f u = 1) (gu : g u = 1) : f = g := by
  rcases le_total s r with h|h
  · exact adjacency_unique_of_le N u depth tree pf pg ef eg fu gu h
  · exact (adjacency_unique_of_le N u depth tree pg pf eg ef gu fu h).symm

end CatLib
