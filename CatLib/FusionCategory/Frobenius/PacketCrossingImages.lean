/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:12:48 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketProductDetection

/-! # The exchanged displacement lies in both images on the tail fixed space -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {n r : ℕ} {S : Finset ℕ}
    {l p q c : S} (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))
local notation "D" => packetStep (S := S) n r p q
local notation "N" => packet (n := n) r p q
local notation "T" => bothEnds (S := S) n r
open Defect


def imageSum (l p q c : S) :=
  (fixed B p q).map (changeMap B p c) ⊔ (fixed B p q).map (changeMap B q l)

theorem image_dimension {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (H : Submodule ℂ V) (P : End ℂ V) :
    finrank ℂ (H.map P) + finrank ℂ ↥(H ⊓ LinearMap.ker P) = finrank ℂ H := by
  let F := P.comp H.subtype
  have image : LinearMap.range F = H.map P := by
    ext v
    exact ⟨fun ⟨x,h⟩ => ⟨x.val,x.property,h⟩,fun ⟨x,h,e⟩ => ⟨⟨x,h⟩,e⟩⟩
  have ker : (LinearMap.ker F).map H.subtype = H ⊓ LinearMap.ker P := by
    ext v
    exact ⟨fun ⟨x,h,e⟩ => e ▸ (show x.val ∈ H ⊓ LinearMap.ker P from ⟨x.property,h⟩),
      fun h => ⟨⟨v,h.1⟩,h.2,rfl⟩⟩
  rw [← image,← ker,Submodule.finrank_map_subtype_eq,F.finrank_range_add_finrank_ker]

/-- The twist skipping the second omitted point preserves the tail fixed space. -/
theorem keep_fixed (ok : S ⊆ Finset.Icc 1 n) (pq : CyclicGap p q) (qc : CyclicGap q c)
    {v : B} (hv : v ∈ fixed B p q) : B.ρ (T p c) v ∈ fixed B p q := by
  intro a d ap dp aq dq
  have co := (commute_of_separated ok (CyclicGap.sep pq qc aq dq)).map B.ρ
  rw [← End.mul_apply,co.eq,End.mul_apply,hv a d ap dp aq dq]

theorem crossing_images (ok : S ⊆ Finset.Icc 1 n) (pq : Gap p q) (qc : Gap q c) (l : S) :
    crossingValues B l p q c ≤
      (fixed B p q).map (changeMap B p c) ⊓ (fixed B p q).map (changeMap B q l) := by
  rintro _ ⟨v,hv,rfl⟩
  have back : B.ρ (T l q * T p c) v = v := sub_eq_zero.mp hv.2
  rw [map_mul,End.mul_apply,both_swap n r l q] at back
  refine ⟨⟨v,hv.1,rfl⟩, -B.ρ (T p c) v,
    Submodule.neg_mem _ (keep_fixed B ok (.inl pq) (.inl qc) hv.1),?_⟩
  change B.ρ (T q l) (-(B.ρ (T p c) v)) - (-(B.ρ (T p c) v)) = B.ρ (T p c) v - v
  rw [map_neg,back]
  abel

theorem image_sum_le (ok : S ⊆ Finset.Icc 1 n) (pq : Gap p q) (qc : Gap q c)
    (first : ∀ i : S, p ≤ i) (last : ∀ i : S, i ≤ l) : imageSum B l p q c ≤ fixed B p q := by
  have lp : CyclicGap l p := .inr ⟨(pq.lt.trans qc.lt).trans_le (last c),fun i => ⟨first i,last i⟩⟩
  apply sup_le
  · rintro _ ⟨v,hv,rfl⟩
    exact Submodule.sub_mem _ (keep_fixed B ok (.inl pq) (.inl qc) hv) hv
  rintro _ ⟨v,hv,rfl⟩
  have m : B.ρ (T l q) v ∈ fixed B p q := by
    intro a d ap dp aq dq
    have co := (commute_of_separated ok (CyclicGap.sep lp (.inl pq) ap dp)).map B.ρ
    rw [← End.mul_apply,co.eq,End.mul_apply,hv a d ap dp aq dq]
  rw [both_swap n r l q] at m
  exact Submodule.sub_mem _ m hv

end CatLib.Frobenius.External.Chord.PacketTest
