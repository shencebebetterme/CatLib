/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 01:11:12 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketBranches

/-! # Normalizing an active set by one rotation -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth.Association.Blocks
open ArtinBraid BraidPadding Disk Disk.Intervals Disk.Cuts Sphere External Function
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 470000

variable {n m i j k l d r : ℕ}

def shift (A : Finset ℕ) (k : ℕ) := A.image (· + k)

variable {A : Finset ℕ}

theorem shift_card (A : Finset ℕ) (k : ℕ) : (shift A k).card = A.card :=
  Finset.card_image_of_injective _ fun _ _ e => Nat.add_right_cancel e

theorem shift_count (A : Finset ℕ) (k j : ℕ) :
    ((shift A k).filter (· ≤ j+k)).card = (A.filter (· ≤ j)).card := by
  rw [shift,Finset.filter_image,Finset.card_image_of_injective _ (fun _ _ e =>
    Nat.add_right_cancel e)]
  simp

def movedMask (ok : shift A k ⊆ Finset.Icc 1 n) : Mask n A.card :=
  ⟨Delete.index (shift A k),(Delete.mask ok).le,(Delete.mask ok).total.trans (shift_card _ _)⟩

theorem moved_count (ok : A ⊆ Finset.Icc 1 n) (t : shift A k ⊆ Finset.Icc 1 n) (j : ℕ) :
    (movedMask t).count (j+k) = (Delete.mask ok).count j := by
  simp only [Mask.count,movedMask,Delete.mask,Delete.count ok,Delete.count t,shift_count]

def enumeration (A : Finset ℕ) : (Finset.Icc 1 A.card : Finset ℕ) ≃o A :=
  ((Finset.Icc 1 A.card).orderIsoOfFin (k := A.card) (by
    rw [Nat.card_Icc]; omega)).symm.trans (A.orderIsoOfFin rfl)

theorem normalize (ok : A ⊆ Finset.Icc 1 n) (a : 0 < A.card) :
    ∃ (k : ℕ) (q : Division n A.card), q.marks = shift A k ∧
      (∀ j ∈ A, j+k ≤ n) ∧ ∀ j, q.mask.count (j+k) = (Delete.mask ok).count j := by
  let e := enumeration A
  let c : Finset.Icc 1 A.card := ⟨A.card,Finset.mem_Icc.mpr ⟨a,le_rfl⟩⟩
  let k := n - (e c).val
  have b := (Finset.mem_Icc.mp (ok (e c).property)).2
  have top : (e c).val + k = n := Nat.add_sub_of_le b
  have limit (j) (h : j ∈ A) : j+k ≤ n := by
    obtain ⟨i,v⟩ := e.surjective ⟨j,h⟩
    have t : i ≤ c := (Finset.mem_Icc.mp i.property).2
    have l : (e i).val ≤ (e c).val := e.monotone t
    rw [v] at l
    exact (Nat.add_le_add_right l _).trans top.le
  have sh : shift A k ⊆ Finset.Icc 1 n := by
    intro z h
    obtain ⟨j,m,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (ok m)).1.trans (Nat.le_add_right _ _),limit j m⟩
  let f (j : ℕ) := if h : j ∈ Finset.Icc 1 A.card then (e ⟨j,h⟩).val + k else 0
  have z : f 0 = 0 := by simp [f]
  have last : f A.card = n := by unfold f; rw [dite_eq_left c.property]; exact top
  have count (j) (h : j ≤ A.card) : (movedMask sh).count (f j) = j := by
    rcases Nat.eq_zero_or_pos j with rfl|pos
    · rw [z,Mask.count_zero]
    have t := Finset.mem_Icc.mpr ⟨pos,h⟩
    unfold f; rw [dite_eq_left t,moved_count ok sh]
    exact Delete.ordered_count e ok ⟨j,t⟩
  let q : Division n A.card := ⟨movedMask sh,f,z,last,count⟩
  refine ⟨k,q,?_,limit,moved_count ok sh⟩
  ext i
  constructor
  · intro h
    obtain ⟨j,t,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_image.mpr ⟨_,(e ⟨j,t⟩).property,by change _ = f j; unfold f; rw [dite_eq_left t]⟩
  intro h
  obtain ⟨j,t,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨i,v⟩ := e.surjective ⟨j,t⟩
  refine Finset.mem_image.mpr ⟨i.val,i.property,?_⟩
  change f i.val = j+k
  unfold f; rw [dite_eq_left i.property]
  exact congrArg (fun x : A => x.val + k) v

end CatLib.Frobenius.Growth.Association.Blocks
