/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 01:10:26 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LiftPacketBraid

/-! # Both branches of every full face lift to one face in the block chart -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth.Association.Blocks
open ArtinBraid BraidPadding Disk Disk.Intervals Disk.Cuts Sphere External Function
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 470000

variable {n m i j k l d r : ℕ}

abbrev Face (m : ℕ) := OrderedFace m (Finset.Icc 1 m)

theorem full_marks (f : Face m) : f.marks = Finset.Icc 1 m :=
  Finset.eq_of_subset_of_card_le f.valid f.size.ge

namespace Division
variable (p : Division n m)

theorem cut_le (hi : i ∈ Finset.Icc 1 m) (hj : j ∈ Finset.Icc 1 m) :
    p.cut i ≤ p.cut j ↔ i ≤ j := by
  constructor
  · intro e
    have a := p.mask.mono e
    rwa [p.count _ (Finset.mem_Icc.mp hi).2,p.count _ (Finset.mem_Icc.mp hj).2] at a
  intro e
  exact p.le e (Finset.mem_Icc.mp hj).2

theorem inside (hi : i ∈ Finset.Icc 1 m) (hj : j ∈ Finset.Icc 1 m) :
    inner p.marks (p.cut i) (p.cut j) = (inner (Finset.Icc 1 m) i j).image p.cut := by
  rw [Cuts.inner,marks,Finset.filter_image,Cuts.inner]
  exact congrArg (Finset.image p.cut) (Finset.filter_congr fun _ hk =>
    and_congr (p.cut_le hi hk) (p.cut_le hk hj))

theorem outside (hi : i ∈ Finset.Icc 1 m) (hj : j ∈ Finset.Icc 1 m) :
    outer p.marks (p.cut i) (p.cut j) = (outer (Finset.Icc 1 m) i j).image p.cut := by
  rw [Cuts.outer,marks,Finset.filter_image,Cuts.outer]
  exact congrArg (Finset.image p.cut) (Finset.filter_congr fun _ hk =>
    or_congr (p.cut_le hk hi) (p.cut_le hj hk))

theorem proper (h : Proper (Finset.Icc 1 m) i j) :
    Proper p.marks (p.cut i) (p.cut j) := by
  obtain ⟨hi,hj,ij,a,b⟩ := h
  refine ⟨Finset.mem_image_of_mem _ hi,Finset.mem_image_of_mem _ hj,
    p.lt ij (Finset.mem_Icc.mp hj).2,?_,?_⟩
  · rw [p.inside hi hj,p.size]
    rw [Nat.card_Icc] at a
    exact lt_of_le_of_lt Finset.card_image_le (by omega)
  rw [p.outside hi hj,p.size]
  rw [Nat.card_Icc] at b
  exact lt_of_le_of_lt Finset.card_image_le (by omega)

def face {A : Finset ℕ} (size : A.card = m) (f : Face m) (b : GroupOn n) :
    OrderedFace n A :=
  ⟨b,p.marks,p.cut f.i,p.cut f.j,p.valid,p.size.trans size.symm,
    p.proper (by simpa only [full_marks f] using f.proper)⟩

end Division

variable {A : Finset ℕ} {p q : Division n m} {b : GroupOn n}

theorem Moves.face (size : A.card = m) (f : Face m) (h : Moves r p q b f.braid) :
    (p.face size f b).branch r ≤ orderedMoving r 1 q.marks ∧
      f.branch r ≤ ((p.face size f b).branch r).map (Delete.orderedMap q.mask r) := by
  change orderedMoving r b (inner p.marks (p.cut f.i) (p.cut f.j)) ⊔
    orderedMoving r b (outer p.marks (p.cut f.i) (p.cut f.j)) ≤ _ ∧ _
  constructor
  · rw [← h.group]
    exact sup_le (moving_mono (inner_le ..)) (moving_mono (outer_le ..))
  have t := f.proper
  rw [full_marks] at t
  simp only [OrderedFace.branch,Division.face,p.inside t.1 t.2.1,p.outside t.1 t.2.1,
    full_marks f,Subgroup.map_sup]
  exact sup_le_sup (h.covers _ (inner_le ..)) (h.covers _ (outer_le ..))

theorem Division.lift_face (q : Division n m) (size : A.card = m) (r : ℕ) (f : Face m) :
    ∃ t : OrderedFace n A, t.branch r ≤ orderedMoving r 1 q.marks ∧
      f.branch r ≤ (t.branch r).map (Delete.orderedMap q.mask r) := by
  obtain ⟨p,b,h⟩ := lift q r f.braid⁻¹
  have k := h.inv
  rw [inv_inv] at k
  exact ⟨p.face size f b⁻¹,k.face size f⟩

end CatLib.Frobenius.Growth.Association.Blocks
