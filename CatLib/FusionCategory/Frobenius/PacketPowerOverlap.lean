/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 12:01:33 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketChainRank

/-! # Rank constraints for every power of an interior motion -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {n r : ℕ} {S : Finset ℕ}
    {p q c : S} (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))
local notation "D" => packetStep (S := S) n r p q
local notation "N" => packet (n := n) r p q
local notation "T" => bothEnds (S := S) n r
open Defect
local notation "G" => orderedMoving (n := n) r 1 S

variable {W : Type} [AddCommGroup W] [Module ℂ W] {M : S → End ℂ W}

variable {A J : Finset S} {i j k : S}

theorem repeated_right (card : 2 ≤ A.card) (hj : j ∈ J) (hk : k ∈ J)
    (jk : j ≤ k) (t : ℕ) :
    chainValues M A J (List.replicate t j) ≤
      (LinearMap.range (M j - 1) ⊓ LinearMap.range (M k - 1)).map (M j ^ t) := by
  induction t generalizing J with
  | zero =>
    rw [List.replicate_zero,chainValues,pow_zero]
    intro v hv
    exact ⟨v,⟨interval_range card hj hv,interval_range card hk hv⟩,rfl⟩
  | succ t ih =>
    rw [List.replicate_succ,chainValues,pow_succ']
    rintro _ ⟨_,w,hw,rfl⟩
    have le := ih (J := J.filter (j ≤ ·)) (Finset.mem_filter.mpr ⟨hj,le_rfl⟩)
      (Finset.mem_filter.mpr ⟨hk,jk⟩)
    obtain ⟨z,hz,rfl⟩ := le hw
    exact ⟨z,hz,rfl⟩

def powerOverlap (M : S → End ℂ W) (i j k : S) (t : ℕ) : Submodule ℂ W :=
  (LinearMap.range (M i - 1) ⊓ LinearMap.range (M j - 1)) ⊓
    (LinearMap.range (M j - 1) ⊓ LinearMap.range (M k - 1)).map (M j ^ t)

theorem repeated_le_overlap (card : 2 ≤ A.card) (hi : i ∈ A) (hj : j ∈ A) (hk : k ∈ A)
    (ij : i ≤ j) (jk : j ≤ k) (t : ℕ) :
    chainValues M A A (List.replicate t j) ≤ powerOverlap M i j k t := by
  apply le_inf _ (repeated_right card hj hk jk t)
  cases t with
  | zero =>
    rw [List.replicate_zero,chainValues]
    exact le_inf (interval_range card hi) (interval_range card hj)
  | succ t =>
    rw [List.replicate_succ,chainValues]
    refine inf_le_left.trans (le_inf (interval_range card ?_) (interval_range card ?_))
    · exact Finset.mem_filter.mpr ⟨hi,ij⟩
    exact Finset.mem_filter.mpr ⟨hj,le_rfl⟩

theorem replicate_sorted (j : S) (t : ℕ) : (List.replicate t j).Pairwise (· ≤ ·) := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [List.replicate_succ,List.pairwise_cons]
      exact ⟨fun x hx => by rw [(List.mem_replicate.mp hx).2],ih⟩

variable {B} [FiniteDimensional ℂ B] [FiniteDimensional ℂ W]
    (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card) (hr : 0 < r) (irr : B.ρ.IsIrreducible)
    (pq : Gap p q) (qc : Gap q c) (first : ∀ z : S, p ≤ z)
include ok size hr irr pq qc first

theorem overlap_rank (M : S → End ℂ W)
    (hi : i ∈ active p q) (hj : j ∈ active p q) (hk : k ∈ active p q)
    (ij : i ≤ j) (jk : j ≤ k) (t : ℕ) :
    finrank ℂ (invisible B) * finrank ℂ (intertwining B p q M) ≤
      finrank ℂ (powerOverlap M i j k t) := by
  have card : 2 ≤ (active p q).card := by rw [active_card pq.lt.ne]; omega
  have later (x : S) (hx : x ∈ List.replicate t j) : q < x := by
    rw [(List.mem_replicate.mp hx).2]
    exact active_after pq first hj
  have sorted := replicate_sorted j t
  exact (chain_rank pq first ok size hr irr qc later sorted M).trans
    (Submodule.finrank_mono (repeated_le_overlap card hi hj hk ij jk t))

end CatLib.Frobenius.External.Chord.PacketTest
