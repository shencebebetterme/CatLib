/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 08:14:15 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.BandSupport

/-! # Stabilizers in the original braid group -/

@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External
open ArtinBraid Sphere Disk Disk.Intervals Disk.Cuts Boundary groupCohomology TwistQuotient
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {n r : ℕ} {S T U : Finset ℕ}
namespace Chord
open AffineImage Module

def braidLift (K : Subgroup (orderedMoving (n := n) r 1 S)) : Subgroup (GroupOn n) :=
  (((K.map (orderedMoving r (1 : GroupOn n) S).subtype).comap
    (projection r (endpointPerm n).ker)).map (endpointPerm n).ker.subtype)

theorem braidLift_iff (K : Subgroup (orderedMoving (n := n) r 1 S))
    {h : (endpointPerm n).ker} {g : orderedMoving (n := n) r 1 S}
    (eq : g.val = projection r _ h) : h.val ∈ braidLift K ↔ g ∈ K := by
  constructor
  · rintro ⟨x,hx,e⟩
    have : x = h := Subtype.ext e
    subst x
    obtain ⟨y,hy,ey⟩ := hx
    exact (show y = g from Subtype.ext (ey.trans eq.symm)) ▸ hy
  intro hg
  exact ⟨h,⟨g,hg,eq⟩,rfl⟩

theorem twist_lift (K : Subgroup (orderedMoving (n := n) r 1 S)) (ok : S ⊆ Finset.Icc 1 n)
    {u v : S} (uv : u < v) :
    twist (strand n) u.val (v.val-u.val) ∈ braidLift K ↔ bothEnds n r u v ∈ K := by
  have eq : (bothEnds n r u v).val = projection r _ (between n u.val v.val) := by
    rw [both_lt uv,edge_val _ _ uv,reorder_one]
  rw [← between_val (show u.val < v.val from uv) (Finset.mem_Icc.mp (ok v.property)).2]
  exact braidLift_iff _ eq

theorem pull_lift {a : GroupOn n} (e : orderedMoving r a T = orderedMoving r 1 S)
    (K : Subgroup (orderedMoving (n := n) r 1 S)) (ok : T ⊆ Finset.Icc 1 n)
    {u v : T} (uv : u < v) :
    MulAut.conj a (twist (strand n) u.val (v.val-u.val)) ∈ braidLift K ↔
      packetPull (moving_inverse e) (bothEnds n r u v) ∈ K := by
  let h := between n u.val v.val
  have eq : (packetPull (moving_inverse e) (bothEnds n r u v)).val =
      projection r _ (reorderPure a h) := by
    change reorder r (a⁻¹)⁻¹ (bothEnds n r u v).val = _
    rw [inv_inv,both_lt uv,edge_val _ _ uv,reorder_one]
    rfl
  rw [← between_val (show u.val < v.val from uv) (Finset.mem_Icc.mp (ok v.property)).2]
  exact braidLift_iff _ eq

theorem lift_test {V : Type} [AddCommGroup V] [Module ℂ V]
    (τ : Representation ℂ (orderedMoving (n := n) r 1 S) V) {g : GroupOn n}
    {x : V} (miss : g ∉ braidLift (stabilizes τ x)) (mem : g ∈ braidLift
      (⊤ : Subgroup (orderedMoving (n := n) r 1 S))) :
    ∃ A : End ℂ V, A x ≠ 0 ∧ ∀ y, g ∈ braidLift (stabilizes τ y) → A y = 0 := by
  obtain ⟨h,hh,rfl⟩ := mem
  obtain ⟨t,_,e⟩ := hh
  exact ⟨τ t - 1,fun z => miss ((braidLift_iff _ e).mpr (sub_eq_zero.mp z)),
    fun y z => sub_eq_zero.mpr ((braidLift_iff _ e).mp z)⟩

variable {B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)} [FiniteDimensional ℂ B]
    {β : cocycles₁ B} {x : S → B}
local notation "F" => delta (homogeneous β)

theorem WindowWitness.before_end (w : WindowWitness B β x) (size : 6 ≤ S.card)
    {a t z : S} (tz : Gap t z) (za : CyclicGap z a) :
    ∃ y ∈ LinearMap.range (F a t), y ≠ 0 ∧
      ∀ u v : S, u < v → v < t → a ≤ u → F u v y = 0 := by
  have hit := (w.hit_next size (.inl tz) za).1
  rw [w.rules.symm t a] at hit
  refine ⟨_,⟨(x t,1),rfl⟩,hit,?_⟩
  intro u v uv vt au
  have comm : Commute (F u v) (F a t) :=
    (((commute_of_separated w.ok (show Separated u v a t by unfold Separated; grind)).map
      (homogeneous β)).sub_left (Commute.one_left _)).sub_right (Commute.one_right _)
  rw [← End.mul_apply,comm.eq,End.mul_apply,w.support u v t (uv.trans vt).ne.symm vt.ne.symm,map_zero]

end Chord
end CatLib.Frobenius.External
