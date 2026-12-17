/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:32:28 +08:00
-/
module

public import CatLib.RepresentationTheory.YoungTableau

/-! # Removing the first row of a partition

The depth is the number of boxes below the first row. Numbering these
boxes by a tableau of the tail realizes the inclusion of the lower
diagram as an injection of labels.
-/

@[expose] public section
noncomputable section
namespace CatLib.Specht
open YoungDiagram
variable {n r : ℕ}

def firstRow (p : Nat.Partition n) := (ofPartition p).rowLen 0

def depth (p : Nat.Partition n) := n - firstRow p

theorem firstRow_le (p : Nat.Partition n) : firstRow p ≤ n := by
  rw [firstRow,rowLen_eq_card]
  exact (Finset.card_filter_le _ _).trans (card_ofPartition p).le

theorem depth_le (p : Nat.Partition n) : depth p ≤ n := Nat.sub_le _ _

def belowCells (D : YoungDiagram) : Finset (ℕ × ℕ) :=
  (D.cells.filter fun x => x.1 ≠ 0).image fun x => (x.1 - 1,x.2)

theorem mem_belowCells {D : YoungDiagram} {i j : ℕ} :
    (i,j) ∈ belowCells D ↔ (i+1,j) ∈ D := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,h,e⟩ := Finset.mem_image.mp h
    obtain ⟨hm,hn⟩ := Finset.mem_filter.mp h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    dsimp only at hn ⊢
    rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn)]
    exact hm
  · intro h
    exact Finset.mem_image.mpr ⟨(i+1,j),Finset.mem_filter.mpr ⟨h,Nat.succ_ne_zero _⟩,rfl⟩

def below (D : YoungDiagram) : YoungDiagram where
  cells := belowCells D
  isLowerSet := by
    rintro ⟨i,j⟩ ⟨a,b⟩ h hm
    exact mem_belowCells.mpr (D.up_left_mem (Nat.succ_le_succ h.1) h.2 (mem_belowCells.mp hm))

theorem below_card (p : Nat.Partition n) : (below (ofPartition p)).card = depth p := by
  change (belowCells _).card = _
  rw [belowCells,Finset.card_image_iff.mpr]
  · have count := Finset.card_filter_add_card_filter_not (s := (ofPartition p).cells)
      (fun x => x.1 = 0)
    have e : ((ofPartition p).cells).card = n := card_ofPartition p
    rw [depth, firstRow, rowLen_eq_card, YoungDiagram.row]
    rw [e] at count
    exact (Nat.sub_eq_of_eq_add' count.symm).symm
  · rintro ⟨a,b⟩ ha ⟨c,d⟩ hc h
    have h₁ := (Finset.mem_filter.mp ha).2
    have h₂ := (Finset.mem_filter.mp hc).2
    obtain ⟨h₃,h₄⟩ := Prod.mk.inj h
    dsimp only at h₁ h₂ h₃ h₄
    exact Prod.ext (by dsimp; omega) h₄

def tail (p : Nat.Partition n) : Nat.Partition (depth p) :=
  (below (ofPartition p)).toPartition (below_card p)

@[simp] theorem diagram_tail (p : Nat.Partition n) :
    ofPartition (tail p) = below (ofPartition p) := ofPartition_toPartition _

theorem mem_tail (p : Nat.Partition n) (i j : ℕ) :
    (i,j) ∈ ofPartition (tail p) ↔ (i+1,j) ∈ ofPartition p := by
  rw [diagram_tail]
  exact mem_belowCells

theorem tail_rowLen (p : Nat.Partition n) (i : ℕ) :
    (ofPartition (tail p)).rowLen i = (ofPartition p).rowLen (i+1) := by
  have iff (j : ℕ) : j < (ofPartition (tail p)).rowLen i ↔ j < (ofPartition p).rowLen (i+1) := by
    rw [← mem_iff_lt_rowLen,← mem_iff_lt_rowLen,mem_tail]
  exact le_antisymm (le_of_not_gt (fun h => (lt_irrefl _) ((iff _).mp h)))
    (le_of_not_gt (fun h => (lt_irrefl _) ((iff _).mpr h)))

theorem firstRow_tail_le (p : Nat.Partition n) : firstRow (tail p) ≤ n - depth p := by
  rw [firstRow,tail_rowLen]
  have h : (ofPartition p).rowLen (0+1) ≤ firstRow p := rowLen_anti _ 0 _ (Nat.zero_le _)
  unfold depth
  have := firstRow_le p
  omega

end CatLib.Specht
