/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 01:11:50 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketNormalization

/-! # Rotating the active cuts does not change the quotient after deletion -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth.Association.Blocks
open ArtinBraid BraidPadding Disk Disk.Intervals Disk.Cuts Sphere External Function
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 170000

variable {n m i j k l d r : ℕ}

variable {A : Finset ℕ}
open Chord

theorem shifted_between (r : ℕ) (ij : i < j) (jn : j+k ≤ n) :
    reorder r (Disk.rotation n ^ k) (projection r _ (between n i j)) =
      projection r _ (between n (i+k) (j+k)) := by
  apply congrArg (projection r (Pure n))
  apply Subtype.ext
  change MulAut.conj (Disk.rotation n ^ k) (between n i j).val = _
  rw [between_val ij (by omega),between_val (by omega) jn,
    Double.rotate_twist _ _ _ _ (by omega),Nat.add_sub_add_right]

theorem shifted_moving (r : ℕ) (h : ∀ j ∈ A, j+k ≤ n) :
    orderedMoving r (Disk.rotation n ^ k) A = orderedMoving (n := n) r 1 (shift A k) := by
  rw [orderedMoving,orderedMoving]
  apply congrArg (Subgroup.closure (G := Ordered r n))
  ext g
  constructor
  · rintro ⟨i,hi,j,hj,ij,rfl⟩
    refine ⟨_,Finset.mem_image_of_mem _ hi,_,Finset.mem_image_of_mem _ hj,
      Nat.add_lt_add_right ij k,?_⟩
    rw [reorder_one,shifted_between r ij (h _ hj)]
  rintro ⟨u,hu,v,hv,t,rfl⟩
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv
  have ij := Nat.lt_of_add_lt_add_right t
  exact ⟨i,hi,j,hj,ij,(shifted_between r ij (h _ hj)).trans (reorder_one _).symm⟩

theorem shifted_active (r : ℕ) (ok : A ⊆ Finset.Icc 1 n) (q : Division n A.card)
    (h : ∀ j ∈ A, j+k ≤ n) (e : ∀ j, q.mask.count (j+k) = (Delete.mask ok).count j)
    (x : orderedMoving (n := n) r 1 A) :
    Delete.orderedMap q.mask r (reorder r (Disk.rotation n ^ k) x.val) = Delete.active r ok x := by
  let u := ((Delete.orderedMap q.mask r).comp (reorder r (Disk.rotation n ^ k))).comp
    (orderedMoving r 1 A).subtype
  suffices ⊤ ≤ u.eqLocus (Delete.active r ok) from this (Subgroup.mem_top x)
  apply generated
  intro a b ab
  change Delete.orderedMap q.mask r (reorder r (Disk.rotation n ^ k) (edge n r a b).val) =
    Delete.orderedMap (Delete.mask ok) r (edge n r a b).val
  rw [edge_val n r ab,reorder_one,shifted_between r (show a.val < b.val from ab) (h _ b.property)]
  apply congrArg (projection r (Pure A.card))
  apply Subtype.ext
  have t : a.val < b.val := ab
  have v := h _ b.property
  change q.mask.cut (between n (a.val+k) (b.val+k)).val =
    (Delete.mask ok).cut (between n a b).val
  rw [between_val (by omega) v,between_val t (by omega),
    Mask.cut_twist _ _ _ (by omega),Mask.cut_twist _ _ _ (by omega),
    Nat.add_sub_of_le (show a.val+k ≤ b.val+k by omega),Nat.add_sub_of_le t.le,e,e]

def reordered (f : OrderedFace n A) (a : GroupOn n) : OrderedFace n A :=
  { f with braid := a * f.braid }

theorem branch_map (r : ℕ) (f : OrderedFace n A) (a : GroupOn n) :
    (f.branch r).map (reorder r a) = (reordered f a).branch r := by
  rw [OrderedFace.branch,Subgroup.map_sup,map_reorder,map_reorder]
  rfl

end CatLib.Frobenius.Growth.Association.Blocks
