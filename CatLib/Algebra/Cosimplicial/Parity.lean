/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-25 10:23:57 +08:00
-/
module

public import CatLib.Algebra.Cosimplicial.Bounds
public import CatLib.Algebra.Cosimplicial.Faces

/-! # Faces of the same parity

Explicit ordered blocks handle dimensions one and two. In higher degrees
the general vertex bound fits the specified cutoff.
-/

@[expose] public section
noncomputable section
namespace CatLib.Cosimplicial
open CategoryTheory SimplexCategory Simplicial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

universe u v w
variable {R : Type*} [CommRing R]

variable {m n : ℕ} {A : CosimplicialObject GrpCat.{u}}

theorem linked_zero_two : Linked 1 (δ (n := 1) 0) (δ 2) :=
  linked_one_iff.mpr (Or.inr (by decide))

theorem linked_first_pair : Linked 2 (δ (n := 2) 0) (δ 2) :=
  (linked_gap (f := δ (n := 2) 2) (g := δ 0) 1 3 (by decide) (by decide) (by decide)).symm

theorem linked_last_pair : Linked 2 (δ (n := 2) 1) (δ 3) :=
  linked_gap 0 2 (by decide) (by decide) (by decide)

/-- The low-dimensional cases use precisely the pairs that occur in the two products. -/
theorem linked_parity {i j : Fin (m+2)}
    (hne : i ≠ j) (he : i.val % 2 = j.val % 2) : Linked (cutoff m) (δ i) (δ j) := by
  by_cases h : 3 ≤ m
  · apply linked_of_length
    simp only [cutoff, ite_eq_right (not_lt.mpr h)]
    omega
  have h' : m = 1 ∨ m = 2 := by omega
  rcases h' with rfl | rfl
  · have k : (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) := by revert i j; decide
    rcases k with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact linked_zero_two
    · exact linked_zero_two.symm
  · have k : (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨
        (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) := by revert i j; decide
    rcases k with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact linked_first_pair
    · exact linked_first_pair.symm
    · exact linked_last_pair
    · exact linked_last_pair.symm

theorem face_commute (h : GroupCommutativeTo n A) (d : m ≤ n)
    {i j : Fin (m+2)} (hne : i ≠ j) (he : i.val % 2 = j.val % 2) (x y : A.obj ⦋m⦌) :
    Commute (A.δ i x) (A.δ j y) := h _ _ ((linked_parity hne he).mono (cutoff_mono d)) x y

theorem mem_evens {i : Fin (m+2)} : i ∈ evens m ↔ i.val % 2 = 0 := by
  simp [evens, List.mem_finRange]

theorem mem_odds {i : Fin (m+2)} : i ∈ odds m ↔ i.val % 2 = 1 := by
  simp [odds, List.mem_finRange]

theorem nodup_evens (n : ℕ) : (evens n).Nodup := (List.nodup_finRange _).filter _
theorem nodup_odds (n : ℕ) : (odds n).Nodup := by
  rw [odds, List.nodup_reverse]
  exact (List.nodup_finRange _).filter _

end CatLib.Cosimplicial
