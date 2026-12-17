/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 18:34:26 +08:00
-/
module

public import CatLib.RepresentationTheory.YoungTail

/-! # Padding a partition by its first row

For a shape of size `r` the new row of size `n-r` fits precisely when
`r + firstRow q ≤ n`. This is inverse to taking the depth and tail.
-/

@[expose] public section
noncomputable section
namespace CatLib.Specht
open YoungDiagram
variable {n r : ℕ}

def padCells (D : YoungDiagram) (a : ℕ) : Finset (ℕ × ℕ) :=
  ({0} ×ˢ Finset.range a) ∪ D.cells.image fun x => (x.1 + 1,x.2)

private theorem pad_zero {D : YoungDiagram} {a j : ℕ} :
    (0,j) ∈ padCells D a ↔ j < a := by simp [padCells]

private theorem pad_succ {D : YoungDiagram} {a i j : ℕ} :
    (i+1,j) ∈ padCells D a ↔ (i,j) ∈ D := by
  simp [padCells]

def padDiagram (D : YoungDiagram) (a : ℕ) (h : D.rowLen 0 ≤ a) : YoungDiagram where
  cells := padCells D a
  isLowerSet := by
    rintro ⟨b,c⟩ ⟨i,j⟩ le hm
    have hi : i ≤ b := le.1
    have hj : j ≤ c := le.2
    cases i <;> cases b
    · exact pad_zero.mpr (hj.trans_lt (pad_zero.mp hm))
    · exact pad_zero.mpr (hj.trans_lt ((mem_iff_lt_rowLen.mp
        (D.up_left_mem (Nat.zero_le _) le_rfl (pad_succ.mp hm))).trans_le h))
    · exact (Nat.not_succ_le_zero _ hi).elim
    · exact pad_succ.mpr (D.up_left_mem (Nat.le_of_succ_le_succ hi) hj (pad_succ.mp hm))

private theorem pad_card (D : YoungDiagram) (a : ℕ) (h : D.rowLen 0 ≤ a) :
    (padDiagram D a h).card = a + D.card := by
  change (padCells D a).card = _
  have inj : Function.Injective (fun x : ℕ × ℕ => (x.1 + 1,x.2)) :=
    fun _ _ e => Prod.ext (Nat.succ.inj (Prod.mk.inj e).1) (Prod.mk.inj e).2
  rw [padCells, Finset.card_union_of_disjoint,Finset.card_image_of_injective _ inj]
  · simp
  · apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hy
    simp at hx

/-- EGNO's shape obtained from `q` by adjoining the part `n-r`. -/
def pad (n : ℕ) (q : Nat.Partition r) (h : r + firstRow q ≤ n) : Nat.Partition n :=
  let b : (ofPartition q).rowLen 0 ≤ n-r := Nat.le_sub_of_add_le' h
  (padDiagram (ofPartition q) (n-r) b).toPartition (by
    rw [pad_card,card_ofPartition,Nat.sub_add_cancel (by omega)])

theorem pad_mem_zero (q : Nat.Partition r) (h : r + firstRow q ≤ n) (j : ℕ) :
    (0,j) ∈ ofPartition (pad n q h) ↔ j < n-r := by
  rw [pad,ofPartition_toPartition]
  exact pad_zero

theorem pad_mem_succ (q : Nat.Partition r) (h : r + firstRow q ≤ n) (i j : ℕ) :
    (i+1,j) ∈ ofPartition (pad n q h) ↔ (i,j) ∈ ofPartition q := by
  rw [pad,ofPartition_toPartition]
  exact pad_succ

@[simp] theorem pad_firstRow (q : Nat.Partition r) (h : r + firstRow q ≤ n) :
    firstRow (pad n q h) = n-r := by
  have e (j : ℕ) : j < firstRow (pad n q h) ↔ j < n-r := by
    rw [firstRow,← mem_iff_lt_rowLen,pad_mem_zero]
  exact le_antisymm (le_of_not_gt (fun t => (lt_irrefl _) ((e _).mp t)))
    (le_of_not_gt (fun t => (lt_irrefl _) ((e _).mpr t)))

@[simp] theorem pad_depth (q : Nat.Partition r) (h : r + firstRow q ≤ n) :
    depth (pad n q h) = r := by rw [depth,pad_firstRow]; omega

@[simp] theorem diagram_tail_pad (q : Nat.Partition r) (h : r + firstRow q ≤ n) :
    ofPartition (tail (pad n q h)) = ofPartition q := by
  exact SetLike.ext fun ⟨i,j⟩ => (mem_tail _ i j).trans (pad_mem_succ q h i j)

theorem depth_add_firstRow_tail (p : Nat.Partition n) :
    depth p + firstRow (tail p) ≤ n := by
  have := depth_le p
  have := firstRow_tail_le p
  omega

theorem pad_tail (p : Nat.Partition n) :
    pad n (tail p) (depth_add_firstRow_tail p) = p := by
  apply equivPartition.symm.injective
  apply Subtype.ext
  change ofPartition _ = ofPartition _
  apply SetLike.ext
  rintro ⟨i,j⟩
  cases i with
  | zero =>
    rw [pad_mem_zero,mem_iff_lt_rowLen,depth]
    have := firstRow_le p
    unfold firstRow at *
    omega
  | succ i => rw [pad_mem_succ,mem_tail]

/-- Labels visible under specialization at `n`. -/
abbrev TailLabel (n : ℕ) := Σ r : ℕ, {q : Nat.Partition r // r + firstRow q ≤ n}

theorem tailLabel_ext {x y : TailLabel n} (e : ofPartition x.2.val = ofPartition y.2.val) : x = y := by
  obtain ⟨r,q,h⟩ := x
  obtain ⟨s,p,g⟩ := y
  change ofPartition q = ofPartition p at e
  have eq : r = s := by simpa using congrArg YoungDiagram.card e
  subst s
  have : q = p := equivPartition.symm.injective (Subtype.ext e)
  subst p
  rfl

def depthTailEquiv (n : ℕ) : Nat.Partition n ≃ TailLabel n where
  toFun p := ⟨depth p,tail p,depth_add_firstRow_tail p⟩
  invFun x := pad n x.2.val x.2.property
  left_inv := pad_tail
  right_inv x := tailLabel_ext (diagram_tail_pad x.2.val x.2.property)

end CatLib.Specht
