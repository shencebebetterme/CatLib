/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Selected declarations adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import Mathlib.Combinatorics.Young.YoungDiagram
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section
/-! # Padded row lengths of a Young diagram -/

namespace YoungDiagram

/-- Including trailing zeros in the list of row lengths does not change the sum. -/
theorem sum_rowLen {μ : YoungDiagram} {n : ℕ} (hμ : μ.colLen 0 ≤ n) : ∑ i ∈ Finset.range n, μ.rowLen i = μ.card := by
  have h : (μ.cells : Set (ℕ × ℕ)).MapsTo Prod.fst (Finset.range n) := by
    intro c hc
    have h1 : (c.1, 0) ∈ μ := μ.up_left_mem le_rfl (Nat.zero_le _) ((mem_cells _).1 hc)
    rw [mem_iff_lt_colLen] at h1
    exact Finset.mem_coe.2 (Finset.mem_range.2 (lt_of_lt_of_le h1 hμ))
  rw [YoungDiagram.card, Finset.card_eq_sum_card_fiberwise h]
  exact Finset.sum_congr rfl fun i _ => μ.rowLen_eq_card

/-- Any decreasing finite sequence is the list of row lengths of some diagram,
allowing rows of length zero. -/
theorem exists_rowLen_eq {N : ℕ} (f : Fin N → ℕ) (hf : Antitone f) :
    ∃ μ : YoungDiagram, μ.colLen 0 ≤ N ∧ ∀ i : Fin N, μ.rowLen i = f i := by
  have hs : (List.ofFn f).SortedGE := List.Pairwise.sortedGE (List.pairwise_ofFn.2
    fun i j hij => hf hij.le)
  refine ⟨ofRowLens (List.ofFn f) hs, ?_, fun i => ?_⟩
  · by_contra! h
    obtain ⟨hh, -⟩ := mem_ofRowLens.mp (mem_iff_lt_colLen.mpr h :
      (N, 0) ∈ ofRowLens (List.ofFn f) hs)
    rw [List.length_ofFn] at hh
    exact (Nat.lt_irrefl N) hh
  · simpa using rowLen_ofRowLens (hw := hs) (⟨i.val, by simp⟩ : Fin (List.ofFn f).length)

end YoungDiagram
