/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261212_He_Liu_Palcoux_FibonacciHeckeA3.Impl.Actions.Basic
public import Mathlib.Data.Fintype.Perm

/-! # Reduced words for the 24 simple labels in Theorem 6.1

Words are in increasing length, then lexicographic order. Minimal length is
verified by checking each possible single-generator extension and inducting
on the length of an arbitrary competing expression.
-/

@[expose] public section

namespace CatLib.MoritaClassification.Actions

/-- The label order for the internal end columns. The empty word represents the unit. -/
def word : Fin 24 → List Color :=
  ![[], [s₁], [s₂], [s₃],
    [s₁,s₂], [s₁,s₃], [s₂,s₁], [s₂,s₃], [s₃,s₂],
    [s₁,s₂,s₁], [s₁,s₂,s₃], [s₁,s₃,s₂], [s₂,s₁,s₃], [s₂,s₃,s₂], [s₃,s₂,s₁],
    [s₁,s₂,s₁,s₃], [s₁,s₂,s₃,s₂], [s₁,s₃,s₂,s₁], [s₂,s₁,s₃,s₂], [s₂,s₃,s₂,s₁],
    [s₁,s₂,s₁,s₃,s₂], [s₁,s₂,s₃,s₂,s₁], [s₂,s₁,s₃,s₂,s₁], [s₁,s₂,s₁,s₃,s₂,s₁]]

/-- Send each `sᵢ` to the adjacent transposition of positions `i` and `i+1`. -/
def permutation : List Color → Equiv.Perm (Fin 4)
  | [] => Equiv.refl _
  | c :: w => (permutation w).trans (Equiv.swap c.castSucc c.succ)

theorem labels_bijective : Function.Bijective (fun i => permutation (word i)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · have cert : ∀ i j, (∀ a, permutation (word i) a = permutation (word j) a) → i = j := by
      decide +kernel
    intro i j h
    exact cert i j (fun a => Equiv.congr_fun h a)
  · rw [Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]
    decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
private theorem shorten (c : Color) (i : Fin 24) :
    ∃ j, permutation (word j) = permutation (c :: word i) ∧
      (word j).length ≤ (word i).length + 1 := by
  have cert : ∀ c i, ∃ j, (word j).length ≤ (word i).length + 1 ∧
      ∀ a, permutation (word j) a = permutation (c :: word i) a := by
    decide +kernel
  obtain ⟨j, h, e⟩ := cert c i
  exact ⟨j, Equiv.ext e, h⟩

/-- Each listed word has minimal length among *all* expressions of its permutation. -/
theorem reduced (i : Fin 24) (w : List Color)
    (e : permutation (word i) = permutation w) : (word i).length ≤ w.length := by
  induction w generalizing i with
  | nil =>
    have hi : i = 0 := labels_bijective.1 e
    subst i
    exact le_rfl
  | cons c w ih =>
    obtain ⟨j, hj⟩ := labels_bijective.2 (permutation w)
    obtain ⟨k, hk, hl⟩ := shorten c j
    change permutation (word j) = permutation w at hj
    have hi : i = k := labels_bijective.1 (e.trans
      (by simp only [hk, permutation, hj]))
    subst i
    exact hl.trans (Nat.add_le_add_right (ih j hj) 1)

end CatLib.MoritaClassification.Actions
