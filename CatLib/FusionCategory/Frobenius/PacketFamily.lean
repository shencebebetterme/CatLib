/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 11:57:55 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.AffineFamily
public import CatLib.FusionCategory.Frobenius.PacketRankGap

/-! # Independence of all projected packet classes -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

variable {n r : ℕ} {S : Finset ℕ}
    {p q : S} (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))
local notation "D" => packetStep (S := S) n r p q
local notation "N" => packet (n := n) r p q
variable {W : Type} [AddCommGroup W] [Module ℂ W]

open Defect
variable {B} {ι : Type} [Fintype ι] {M : S → End ℂ W}
    [FiniteDimensional ℂ B] (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card)
    (hr : 0 < r) (irr : B.ρ.IsIrreducible) (pq : Gap p q)
    (s : Defect.Section B) (e : Basis ι ℂ (invisible B))
local notation "L" => intertwining B p q M

def aggregate (f : ι → L) : (ι → B) →ₗ[ℂ] W := {
    toFun v := ∑ i, (f i).val (v i)
    map_add' v u := by simp [Finset.sum_add_distrib]
    map_smul' t v := by simp [Finset.smul_sum] }

/-- A simultaneous coboundary landing in the combined image admits
a primitive in that image. -/
def CanLift (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S)) (p q : S) (M : S → End ℂ W) : Prop :=
  ∀ {ι : Type} [Fintype ι] (f : ι → intertwining B p q M), f ≠ 0 → ∀ v : W,
    (∀ j ∈ active p q, M j v - v ∈ LinearMap.range (aggregate f)) →
      ∃ z : ι → B, ∀ j ∈ active p q, M j (aggregate f z) - aggregate f z = M j v - v

omit [FiniteDimensional ℂ B] in
theorem canLift_of_onto (onto : ∀ f : L, f ≠ 0 → Function.Surjective f.val) :
    CanLift B p q M := by
  intro ι _ f ne v _
  obtain ⟨k,hk⟩ : ∃ k, f k ≠ 0 := by
    by_contra! no
    exact ne (funext no)
  obtain ⟨x,hx⟩ := onto (f k) hk v
  let z : ι → B := fun i => if i = k then x else 0
  have sum : ∑ i, (f i).val (z i) = v := by
    rw [Finset.sum_eq_single k]
    · simp [z,hx]
    · intro i _ ik; simp [z,ik]
    simp
  exact ⟨z,fun j _ => by rw [show aggregate f z = v from sum]⟩

include ok size hr irr pq

omit [FiniteDimensional ℂ B] in
theorem independent_packet (a : ι → ℂ) (v : B)
    (h : N ≤ fixesNegative (∑ i, a i • s.lift (e i)) v) : a = 0 := by
  let u := ∑ i, a i • e i
  have eq : s.lift u = ∑ i, a i • s.lift (e i) := by simp [u]
  rw [← eq] at h
  have z : u = 0 := Subtype.ext (by
    rw [← s.eq u]
    exact packet_detect B (s.lift u) ok size (s.localClass u) hr irr pq v
      (fun j => h (motion_mem j)))
  funext i
  exact (Fintype.linearIndependent_iff.mp e.linearIndependent a z i)

/-- Even allowing a separate primitive for each basis vector, a relation
among their packet displacements forces every coefficient map to vanish. -/
theorem family_zero (f : ι → L) (y : ι → B)
    (h : ∀ j : S, ∑ i, (f i).val (transform (s.lift (e i)) (D j) (y i) - y i) = 0) :
    f = 0 := by
  let : (N).Normal := packet_normal ok pq hr
  let F := aggregate f
  have mem : F ∈ intertwining (copies B ι) p q M := by
    intro j v
    change ∑ i, (f i).val (B.ρ (D j) ((v : ι → B) i)) =
      M j (∑ i, (f i).val ((v : ι → B) i))
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => (f i).property j _
  let b := fun i => s.lift (e i)
  have ann := simultaneous irr N b (independent_packet ok size hr irr pq s e)
    (fun i => (f i).val)
    (fun g v hv => kernel_stable (B := copies B ι) ⟨F,mem⟩ ok hr g (z := v) hv)
    y (propagate (B := copies B ι) (b := together b) ok hr y ⟨F,mem⟩ h)
  funext i
  exact Subtype.ext (ann i)

/-- Lift a global solution to a change of the individual primitives. -/
theorem family_lift (lift : CanLift B p q M)
    (f : ι → L) (y : ι → B) (v : W)
    (h : ∀ j ∈ active p q, ∑ i, (f i).val (transform (s.lift (e i)) (D j) (y i) - y i) =
      M j v - v) : f = 0 := by
  by_contra ne
  obtain ⟨z,hz⟩ := lift f ne v fun j hj =>
    ⟨fun i => transform (s.lift (e i)) (D j) (y i) - y i,h j hj⟩
  apply ne
  apply family_zero ok size hr irr pq s e f (fun i => y i - z i)
  intro j
  by_cases off : j = p ∨ j = q
  · apply Finset.sum_eq_zero
    intro i _
    obtain ⟨x,w⟩ := witness s ok size hr irr (e.ne_zero i)
    rw [inactive w pq j off,sub_self,map_zero]
  have step (i : ι) :
      (f i).val (transform (s.lift (e i)) (D j) (y i - z i) - (y i - z i)) =
      (f i).val (transform (s.lift (e i)) (D j) (y i) - y i) -
      (M j ((f i).val (z i)) - (f i).val (z i)) := by
    have t := difference (s.lift (e i)) (D j) (y i) (y i - z i)
    rw [sub_sub_cancel] at t
    rw [← (f i).property j,← map_sub (f i).val,← map_sub (f i).val,← t]
    exact congrArg (f i).val (by abel)
  rw [Finset.sum_congr rfl (fun i _ => step i),Finset.sum_sub_distrib,Finset.sum_sub_distrib,
    ← map_sum (M j)]
  have hj : j ∈ active p q := by simp [active,(not_or.mp off).1,(not_or.mp off).2]
  exact sub_eq_zero.mpr ((h j hj).trans (hz j hj).symm)

end CatLib.Frobenius.External.Chord.PacketTest
