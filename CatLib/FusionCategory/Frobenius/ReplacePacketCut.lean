/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 01:07:56 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketCutsMask

/-! # Changing one cut while retaining one strand per block -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth.Association.Blocks
open ArtinBraid BraidPadding Disk Disk.Intervals Disk.Cuts Sphere External Function
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 470000

variable {n m i j k l d r : ℕ}

namespace Division
variable (p : Division n m)
def rest (j : ℕ) := p.allCuts.erase (p.cut (j+1))

theorem left_mem (h : j+2 ≤ m) : p.cut j ∈ p.rest j :=
  Finset.mem_erase.mpr ⟨(p.lt (Nat.lt_succ_self _) (by omega)).ne,p.cut_mem (by omega)⟩

theorem right_mem (h : j+2 ≤ m) : p.cut (j+2) ∈ p.rest j :=
  Finset.mem_erase.mpr ⟨(p.lt (Nat.lt_succ_self _) h).ne',p.cut_mem h⟩

theorem apart (h : j+2 ≤ m) (a : k ∈ p.rest j) :
    k ≤ p.cut j ∨ p.cut (j+2) ≤ k := by
  obtain ⟨ne,t⟩ := Finset.mem_erase.mp a
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp t
  have im := (Finset.mem_Icc.mp hi).2
  have : i ≠ j+1 := fun e => ne (congrArg _ e)
  rcases le_or_gt i j with r|r
  · exact .inl (p.le r (by omega))
  exact .inr (p.le (by omega) im)

theorem rest_cover (h : j+2 ≤ m) :
    p.allCuts = insert (p.cut (j+1)) (p.rest j) :=
  (Finset.insert_erase (p.cut_mem (by omega))).symm

theorem replace (h : j+2 ≤ m) (q : Mask n m) (t : ℕ)
    (o : ∀ k, k ≤ p.cut j ∨ p.cut (j+2) ≤ k → q.count k = p.mask.count k)
    (e : q.count t = j+1) :
    ∃ u : Division n m, u.mask = q ∧ u.allCuts = insert t (p.rest j) := by
  let f (i : ℕ) := if i = j+1 then t else p.cut i
  have a : ∀ i, i ≤ m → q.count (f i) = i := by
    intro i im
    unfold f
    split
    · exact e.trans (by omega)
    rw [o _ ?_,p.count i im]
    rcases le_or_gt i j with l|l
    · exact .inl (p.le l (by omega))
    exact .inr (p.le (by omega) im)
  let u : Division n m := ⟨q,f,by simp [f,p.zero],by simp [f,p.last,show m ≠ j+1 by omega],a⟩
  refine ⟨u,rfl,Finset.ext fun x => ?_⟩
  rw [Finset.mem_insert]
  constructor
  · intro hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    change f i = _ ∨ f i ∈ _
    unfold f
    split
    · exact .inl rfl
    right
    have im := (Finset.mem_Icc.mp hi).2
    apply Finset.mem_erase.mpr
    refine ⟨fun l => ?_,p.cut_mem im⟩
    have e := congrArg p.mask.count l
    rw [p.count _ im,p.count _ (by omega)] at e
    contradiction
  rintro (rfl|m)
  · exact Finset.mem_image.mpr ⟨j+1,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,
      ite_eq_left rfl⟩
  obtain ⟨ne,z⟩ := Finset.mem_erase.mp m
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp z
  exact Finset.mem_image.mpr ⟨i,hi,ite_eq_right (fun e => ne (congrArg _ e))⟩

end Division

/-- A block braid realizing a specified braid after deleting the other
strands. Its conjugation carries the full active subgroup to the new one. -/
structure Moves (r : ℕ) (p q : Division n m) (b : GroupOn n) (x : GroupOn m) : Prop where
  act : p.mask.act b = q.mask
  small : p.mask.cut b = x
  group : orderedMoving r b p.marks = orderedMoving r 1 q.marks

variable {p q u : Division n m} {a b : GroupOn n} {x y : GroupOn m}

theorem Moves.inv (h : Moves r p q b x) : Moves r q p b⁻¹ x⁻¹ := by
  refine ⟨?_,?_,moving_inverse h.group⟩
  · rw [← h.act,← Mask.act_mul,inv_mul_cancel,Mask.act_one]
  rw [Mask.cut_inv,← h.act,← Mask.act_mul,inv_mul_cancel,Mask.act_one,h.small]

theorem Moves.mul (f : Moves r q u a x) (g : Moves r p q b y) : Moves r p u (a*b) (x*y) := by
  constructor
  · rw [Mask.act_mul,g.act,f.act]
  · rw [Mask.cut_mul,g.act,f.small,g.small]
  rw [← map_reorder,g.group,map_reorder_one,f.group]

end CatLib.Frobenius.Growth.Association.Blocks
