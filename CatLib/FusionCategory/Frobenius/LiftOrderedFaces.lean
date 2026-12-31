/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 01:12:56 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.RotatedDeletion

/-! # Lifting ordered boundary faces on an arbitrary set of active marks -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.Growth.Association.Blocks
open ArtinBraid BraidPadding Disk Disk.Intervals Disk.Cuts Sphere External Function
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 470000

variable {n m i j k l d r : ℕ}

variable {A : Finset ℕ}

/-- Choose one split in the original configuration for each full face
after contracting the inactive gaps. Both branches lie in the original
active group. Their image under deletion covers the full face. -/
theorem lift_face (r : ℕ) (ok : A ⊆ Finset.Icc 1 n) (a : 0 < A.card) (f : Face A.card) :
    ∃ t : OrderedFace n A, t.branch r ≤ orderedMoving r 1 A ∧
      f.branch r ≤ (t.cut r).map (Delete.active r ok) := by
  obtain ⟨k,q,u,v,c⟩ := normalize ok a
  obtain ⟨t,h,e⟩ := q.lift_face (A := A) rfl r f
  let b := Disk.rotation n ^ k
  have m : orderedMoving r b⁻¹ q.marks = orderedMoving r 1 A :=
    moving_inverse (by rw [u]; exact shifted_moving r v)
  have p : (reordered t b⁻¹).branch r ≤ orderedMoving r 1 A := by
    rw [← branch_map,← m,← map_reorder_one]
    exact Subgroup.map_mono h
  refine ⟨reordered t b⁻¹,p,?_⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := e hx
  have z : reorder r b⁻¹ y ∈ (reordered t b⁻¹).branch r := by
    rw [← branch_map]
    exact ⟨y,hy,rfl⟩
  let g : orderedMoving (n := n) r 1 A := ⟨_,p z⟩
  refine ⟨g,z,?_⟩
  rw [← shifted_active r ok q v c]
  change Delete.orderedMap q.mask r (reorder r b (reorder r b⁻¹ y)) = _
  rw [reorder_mul,mul_inv_cancel,reorder_one]

open Boundary groupCohomology Module

/-- A class on the contracted sphere that is trivial along the original
faces is trivial on every face of that sphere. -/
theorem along (r : ℕ) (ok : A ⊆ Finset.Icc 1 n) (a : 0 < A.card)
    {B : Rep.{0} ℂ (Ordered r A.card)} (d : cocycles₁ B)
    (h : ∀ t : OrderedFace n A,
      TrivialAlong (restrict d (Delete.active r ok)) (t.cut r).subtype) (f : Face A.card) :
    TrivialAlong d (f.branch r).subtype := by
  obtain ⟨t,_,u⟩ := lift_face r ok a f
  obtain ⟨v,w⟩ := h t
  refine ⟨v,fun x => ?_⟩
  obtain ⟨z,m,e⟩ := u x.property
  change B.ρ x.val v - v = d x.val
  rw [← e]
  exact w ⟨z,m⟩

def FullTest (n r : ℕ) : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (τ : Representation ℂ (Ordered r n) V), τ.IsIrreducible →
      JointOn (fun f : Face n => (f.branch r).subtype) (Rep.of τ)

end CatLib.Frobenius.Growth.Association.Blocks
