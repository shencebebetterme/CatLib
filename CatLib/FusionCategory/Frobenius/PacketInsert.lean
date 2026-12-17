/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 08:08:41 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RollSplit
public import CatLib.FusionCategory.Frobenius.PacketChart

/-! # Moving a chosen packet to the last position of an interval -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External
open ArtinBraid Sphere Disk Disk.Intervals Disk.Cuts Boundary groupCohomology TwistQuotient
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {n r : ℕ} {S T U : Finset ℕ}
namespace Chord

structure Insertion (n r : ℕ) (S : Finset ℕ) (i j m : ℕ) where
  marks : Finset ℕ
  ok : marks ⊆ Finset.Icc 1 n
  size : marks.card = S.card
  mem : ∀ u, u ∈ marks ↔ ((u ≤ i ∨ j+m ≤ u) ∧ u ∈ S) ∨ (i ≤ u ∧ u ≤ j ∧ u+m ∈ S)
  eq : orderedMoving r (put (strand n) i j m) marks = orderedMoving r 1 S

theorem insert_packet (r : ℕ) {i j m : ℕ} (ok : S ⊆ Finset.Icc 1 n)
    (hi : i ∈ S) (hm : i+m ∈ S) (hj : j+m ∈ S) (pos : 0 < m)
    (le : i ≤ j) (gap : ∀ u ∈ S, u ≤ i ∨ i+m ≤ u) :
    Nonempty (Insertion n r S i j m) := by
  induction rest : j-i using Nat.strong_induction_on generalizing i S with
  | h rest ih =>
    rcases le.eq_or_lt with rfl|lt
    · refine ⟨⟨S,ok,rfl,?_,?_⟩⟩
      · intro u
        refine ⟨fun h => .inl ⟨gap u h,h⟩,?_⟩
        rintro (h|⟨a,b,_⟩)
        · exact h.2
        exact (le_antisymm b a).symm ▸ hi
      simp [Disk.Intervals.put]
    let A := S.filter fun u => i+m < u
    have memA : j+m ∈ A := Finset.mem_filter.mpr ⟨hj,by omega⟩
    let k := A.min' ⟨_,memA⟩ - m
    have next : k+m ∈ S ∧ i < k := by
      have h := Finset.mem_filter.mp (A.min'_mem ⟨_,memA⟩)
      unfold k
      rw [Nat.sub_add_cancel (by omega)]
      exact ⟨h.1,by omega⟩
    have kj : k ≤ j := by
      have := A.min'_le _ memA
      unfold k
      omega
    have space (u : ℕ) (hu : u ∈ S) : u ≤ i+m ∨ k+m ≤ u := by
      by_cases a : u ≤ i+m
      · exact .inl a
      have := A.min'_le u (Finset.mem_filter.mpr ⟨hu,by omega⟩)
      unfold k
      omega
    let U := S.erase (i+m)
    have hu (u) : u ∈ U ↔ u ≠ i+m ∧ u ∈ S := Finset.mem_erase
    have out (u) (h : u ∈ U) : u ≤ i ∨ k+m ≤ u := by
      rw [hu] at h
      have := gap _ h.2
      have := space _ h.2
      omega
    have l : i ∈ U := (hu _).mpr ⟨by omega,hi⟩
    have b : k+m ∈ U := (hu _).mpr ⟨by omega,next.1⟩
    have no : k ∉ U := fun h => by have := out k h; omega
    let V := insert k U
    have mv (u) : u ∈ V ↔ u = k ∨ u ≠ i+m ∧ u ∈ S := by simp only [V,Finset.mem_insert,hu]
    have valid : V ⊆ Finset.Icc 1 n := by
      intro u h
      rcases (mv u).mp h with rfl|h
      · have := Finset.mem_Icc.mp (ok next.1)
        exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
      exact ok h.2
    obtain ⟨D⟩ := ih (j-k) (by omega) valid (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem b) ((mv _).mpr (.inr ⟨by omega,hj⟩)) kj (by
        intro u h
        rcases Finset.mem_insert.mp h with rfl|h
        · exact .inl le_rfl
        have := out _ h
        omega) rfl
    have card : V.card = S.card := by
      rw [show V = insert k U from rfl,Finset.card_insert_of_notMem no,
        show U = S.erase (i+m) from rfl,Finset.card_erase_add_one hm]
    refine ⟨⟨D.marks,D.ok,D.size.trans card,?_,?_⟩⟩
    · intro u
      rw [D.mem,mv,mv]
      have z : u ∈ S → u ≤ i ∨ u = i+m ∨ k+m ≤ u := by
        intro h
        have := gap _ h
        have := space _ h
        omega
      have y : u+m ∈ S → u+m ≤ i+m ∨ k+m ≤ u+m := space _
      have n₁ := next.1
      have n₂ := next.2
      clear ih
      clear * - z y n₁ n₂ hi hm pos kj
      clear_value k
      grind
    have eq := exchange_moving (n := n) (l := k-i) (m := m) r l
      (by rw [Nat.add_sub_of_le next.2.le]; exact b)
      (by rw [Nat.add_sub_of_le next.2.le]; exact out)
      (fun u h => (Finset.mem_Icc.mp (ok ((hu u).mp h).2)).2)
    rw [Nat.add_sub_of_le next.2.le,show insert (i+m) U = S from Finset.insert_erase hm] at eq
    rw [put_split (strand_artin n) next.2.le kj (Finset.mem_Icc.mp (ok hj)).2,
      ← map_reorder,D.eq,map_reorder_one]
    exact eq

end Chord
end CatLib.Frobenius.External
