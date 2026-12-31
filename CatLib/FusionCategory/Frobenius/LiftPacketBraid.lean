/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 01:09:24 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.LiftPacketExchange

/-! # A lift of every reordered chart through deletion -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth.Association.Blocks
open ArtinBraid BraidPadding Disk Disk.Intervals Disk.Cuts Sphere External Function
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 470000

variable {n m i j k l d r : ℕ}

theorem lift (p : Division n m) (r : ℕ) (x : GroupOn m) :
    ∃ q b, Moves r p q b x := by
  let F (y : GroupOn m) := ∀ v : Division n m, ∃ u a, Moves r v u a y
  have one : F 1 := fun v => ⟨v,1,v.mask.act_one,v.mask.cut_one,rfl⟩
  have mul {y z : GroupOn m} (f : F y) (g : F z) : F (y*z) := by
    intro v
    obtain ⟨u,b,t⟩ := g v
    obtain ⟨w,a,s⟩ := f u
    exact ⟨w,a*b,s.mul t⟩
  have all : F x ∧ F x⁻¹ := by
    have hx : x ∈ Subgroup.closure (Set.range (generator m)) := by
      rw [generator,PresentedGroup.closure_range_of]
      trivial
    induction hx using Subgroup.closure_induction with
    | mem a h =>
      obtain ⟨j,rfl⟩ := h
      exact ⟨fun v => (v.adjacent j r).1,fun v => (v.adjacent j r).2⟩
    | one => exact ⟨one,by rw [inv_one]; exact one⟩
    | mul a b _ _ s t =>
      rw [mul_inv_rev]
      exact ⟨mul s.1 t.1,mul t.2 s.2⟩
    | inv a _ t => exact ⟨t.2,by rw [inv_inv]; exact t.1⟩
  exact all.1 p

theorem cut_reorder (p : Mask n m) (r : ℕ) (b : GroupOn n) (z : Ordered r n) :
    Delete.orderedMap p r (reorder r b z) = reorder r ((p.act b⁻¹).cut b)
      (Delete.orderedMap (p.act b⁻¹) r z) := by
  obtain ⟨g,rfl⟩ := projection_surjective r _ z
  apply congrArg (projection r (Pure m))
  apply Subtype.ext
  exact p.cut_conj g.property b

variable {p q : Division n m} {b : GroupOn n} {x : GroupOn m}

theorem Moves.projection (h : Moves r p q b x) (z : Ordered r n) :
    Delete.orderedMap q.mask r (reorder r b z) =
      reorder r x (Delete.orderedMap p.mask r z) := by
  rw [cut_reorder,h.inv.act,h.small]

theorem Moves.on_interval (h : Moves r p q b x) (ij : i < j) (jm : j ≤ m) :
    Delete.orderedMap q.mask r
        (reorder r b (Sphere.projection r _ (between n (p.cut i) (p.cut j)))) =
      reorder r x (Sphere.projection r _ (between m i j)) := by
  rw [h.projection,Delete.between_map _ r (p.lt ij jm) (p.bound jm) (by
    rw [p.count i (by omega),p.count j jm]
    exact ij),p.count i (by omega),p.count j jm]

/-- The two branches can use the very same block braid. -/
theorem Moves.covers (h : Moves r p q b x) (A : Finset ℕ) (s : A ⊆ Finset.Icc 1 m) :
    orderedMoving r x A ≤ (orderedMoving r b (A.image p.cut)).map (Delete.orderedMap q.mask r) := by
  rw [orderedMoving,Subgroup.closure_le]
  rintro _ ⟨i,hi,j,hj,ij,rfl⟩
  have jm := (Finset.mem_Icc.mp (s hj)).2
  exact ⟨_,Subgroup.subset_closure ⟨_,Finset.mem_image_of_mem _ hi,_,
    Finset.mem_image_of_mem _ hj,p.lt ij jm,rfl⟩,h.on_interval ij jm⟩

end CatLib.Frobenius.Growth.Association.Blocks
