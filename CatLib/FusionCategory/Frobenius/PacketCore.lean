/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 12:14:25 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketChainBoundary

/-! # The middle marks after removing the first two and the last two -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

namespace Extremal

variable {S : Finset ℕ} {p q i j k x y : S} {A : Finset S}
    {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    {M : S → End ℂ W} {I : Submodule ℂ W}

def left (A : Finset S) (j : S) := (A.filter (· ≤ j)).card ≤ 2
def right (A : Finset S) (j : S) := (A.filter (j ≤ ·)).card ≤ 2
def core (A : Finset S) := A.filter fun j => ¬ left A j ∧ ¬ right A j

theorem core_mem : j ∈ core A ↔ j ∈ A ∧ ¬ left A j ∧ ¬ right A j :=
  Finset.mem_filter

theorem left_count (A : Finset S) : (A.filter (left A)).card ≤ 2 := by
  rcases (A.filter (left A)).eq_empty_or_nonempty with e|h
  · simp [e]
  obtain ⟨_,small⟩ := Finset.mem_filter.mp (Finset.max'_mem _ h)
  apply le_trans _ small
  exact Finset.card_le_card fun j hj =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1,Finset.le_max' _ _ hj⟩

theorem right_count (A : Finset S) : (A.filter (right A)).card ≤ 2 := by
  rcases (A.filter (right A)).eq_empty_or_nonempty with e|h
  · simp [e]
  obtain ⟨_,small⟩ := Finset.mem_filter.mp (Finset.min'_mem _ h)
  apply le_trans _ small
  exact Finset.card_le_card fun j hj =>
    Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).1,Finset.min'_le _ _ hj⟩

theorem outside_count (A : Finset S) : (A \ core A).card ≤ 4 := by
  have sub : A \ core A ⊆ A.filter (left A) ∪ A.filter (right A) := by
    intro j
    simp only [Finset.mem_sdiff,core_mem,Finset.mem_union,Finset.mem_filter]
    tauto
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (left_count A) (right_count A)))

theorem core_count (large : 5 ≤ A.card) : 1 ≤ (core A).card := by
  have h := outside_count A
  rw [Finset.card_sdiff_of_subset (show core A ⊆ A from Finset.filter_subset _ _)] at h
  omega

theorem left_lt (h : left A x) (hj : j ∈ core A) : x < j := by
  by_contra! le
  apply (core_mem.mp hj).2.1
  unfold left at *
  refine le_trans (Finset.card_le_card ?_) h
  exact Finset.monotone_filter_right A fun _ _ hi => le_trans hi le

theorem lt_right (h : right A x) (hj : j ∈ core A) : j < x := by
  by_contra! le
  apply (core_mem.mp hj).2.2
  unfold right at *
  refine le_trans (Finset.card_le_card ?_) h
  exact Finset.monotone_filter_right A fun _ _ hi => le_trans le hi

theorem ends_separate (large : 5 ≤ A.card) (h : left A x) (g : right A y) : x < y := by
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (show 0 < (core A).card from lt_of_lt_of_le
    (by decide) (core_count large))
  exact (left_lt h hj).trans (lt_right g hj)

end Extremal
end CatLib.Frobenius.External.Chord.PacketTest
