/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-26 11:24:20 +08:00
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Basic.Real.Basic

/-! # A rank bound for matrices with sparse rows -/

@[expose] public section
noncomputable section

namespace CatLib

open Matrix
open scoped Classical

/-- A matrix with no zero columns must cover the columns with the supports of
a basis of rows. A real upper bound on the weight of each row suffices. -/
theorem card_le_rank_mul_of_sparse_rows {k I J : Type*} [Field k] [Fintype I] [Fintype J]
    (A : Matrix I J k) (w : I → J → ℝ) {D : ℝ}
    (live : ∀ j, ∃ i, A i j ≠ 0)
    (pos : ∀ i j, 0 ≤ w i j) (cover : ∀ i j, A i j ≠ 0 → 1 ≤ w i j)
    (bound : ∀ i, ∑ j, w i j ≤ D) :
    (Fintype.card J : ℝ) ≤ A.rank * D := by
  obtain ⟨B, b, hb, hspan, hlin⟩ := exists_linearIndependent' k A.row
  let := Fintype.ofInjective b hb
  have card : A.rank = Fintype.card B := by
    rw [rank_eq_finrank_span_row, ← hspan]
    exact finrank_span_eq_card hlin
  have hit (j : J) : ∃ t, A (b t) j ≠ 0 := by
    by_contra! miss
    obtain ⟨i, hi⟩ := live j
    have mem : A.row i ∈ Submodule.span k (Set.range (A.row ∘ b)) := by
      rw [hspan]
      exact Submodule.subset_span ⟨i,rfl⟩
    apply hi
    refine Submodule.span_induction (p := fun f _ => f j = 0) ?_ rfl ?_ ?_ mem
    · rintro _ ⟨t,rfl⟩
      exact miss t
    · intro x y _ _ hx hy
      simp [hx,hy]
    · intro a x _ hx
      simp [hx]
  calc
    _ = ∑ _ : J, (1 : ℝ) := by simp
    _ ≤ ∑ j : J, ∑ t : B, w (b t) j := by
      apply Finset.sum_le_sum
      intro j _
      obtain ⟨t,ht⟩ := hit j
      exact (cover _ _ ht).trans
        (Finset.single_le_sum (f := fun t => w (b t) j) (fun _ _ => pos _ _) (Finset.mem_univ t))
    _ ≤ A.rank * D := by
      rw [Finset.sum_comm,card]
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun t _ => bound (b t))

end CatLib
