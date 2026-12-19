/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:23:02 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketSeparatingSpace

/-! # Third contribution modulo the simultaneous overlap -/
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


def overlapQuotient (l p q c : S) := (overlapValues B l p q c).map (allValues B p q).mkQ

def overlapLoss (l p q c : S) :=
  finrank ℂ (sharedQuotient B l p q c) - finrank ℂ (overlapQuotient B l p q c)

variable [FiniteDimensional ℂ B]

private theorem quotient_count (U C : Submodule ℂ B) :
    finrank ℂ (U.map C.mkQ) + finrank ℂ ↥(U ⊓ C) = finrank ℂ U := by
  let F := C.mkQ.comp U.subtype
  have image : LinearMap.range F = U.map C.mkQ := by
    ext v
    exact ⟨fun ⟨x,h⟩ => ⟨x.val,x.property,h⟩,fun ⟨x,h,e⟩ => ⟨⟨x,h⟩,e⟩⟩
  have ker : (LinearMap.ker F).map U.subtype = U ⊓ C := by
    ext v
    constructor
    · rintro ⟨x,h,rfl⟩
      exact ⟨x.property, (Submodule.Quotient.mk_eq_zero C).mp h⟩
    intro h
    exact ⟨⟨v,h.1⟩,(Submodule.Quotient.mk_eq_zero C).mpr h.2,rfl⟩
  rw [← image,← ker,Submodule.finrank_map_subtype_eq,F.finrank_range_add_finrank_ker]

/-- Only directions surviving modulo global solutions can contribute to the loss. -/
theorem overlap_cost (l p q c : S) :
    finrank ℂ (refined B p q c l) + finrank ℂ (refined B q p l c) +
      finrank ℂ (jointFixed B l p q c) + overlapLoss B l p q c ≤ finrank ℂ (fixed B p q) := by
  have count := overlap_count B l p q c
  have one := quotient_count B (sharedValues B l p q c) (allValues B p q)
  have two := quotient_count B (overlapValues B l p q c) (allValues B p q)
  have incl : overlapValues B l p q c ≤ sharedValues B l p q c := inf_le_left
  have mono := Submodule.finrank_mono (Submodule.map_mono (f := (allValues B p q).mkQ) incl)
  have sub := Submodule.finrank_mono (inf_le_inf_left (allValues B p q) incl)
  rw [inf_comm (allValues B p q),inf_comm (allValues B p q)] at sub
  unfold overlapLoss sharedQuotient overlapQuotient
  omega

variable {B} (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card)
    (hr : 0 < r) (irr : B.ρ.IsIrreducible) (pq : Gap p q) (qc : Gap q c)
    (first : ∀ i : S, p ≤ i) (last : ∀ i : S, i ≤ l)

include ok size hr irr pq qc first last in
theorem overlap_bound (collapse : correctable B p q (overlapValues B l p q c)) :
    finrank ℂ (invisible B) ≤ overlapLoss B l p q c := by
  have h := correctable_bound ok size hr irr pq qc first last
    (Y := overlapValues B l p q c) inf_le_left collapse
  unfold overlapLoss overlapQuotient
  omega

variable {b : cocycles₁ B} {x : S → B} (w : WindowWitness B b x)
include w pq qc first last

theorem overlap_lower (six : 6 ≤ S.card) :
    finrank ℂ (fixed B p p) + finrank ℂ (fixed B q q) + 2 * finrank ℂ (invisible B) +
      finrank ℂ (jointFixed B l p q c) + overlapLoss B l p q c ≤ finrank ℂ (fixed B p q) := by
  have lp : CyclicGap l p := .inr ⟨(pq.lt.trans qc.lt).trans_le (last c),fun i => ⟨first i,last i⟩⟩
  have four : Four l p q c := .inl ⟨lp,.inl pq,.inl qc⟩
  have left := refined_bound w six four
  have right := refined_bound w six four.reverse
  have cost := overlap_cost B l p q c
  omega

/-- A different way to obtain the extra copy of the kernel. The only vectors
that need correcting are the exchanged values compatible with both omissions. -/
theorem triple_of_overlap (six : 6 ≤ S.card)
    (collapse : correctable B p q (overlapValues B l p q c)) :
    finrank ℂ (fixed B p p) + finrank ℂ (fixed B q q) + 3 * finrank ℂ (invisible B) +
      finrank ℂ (jointFixed B l p q c) ≤ finrank ℂ (fixed B p q) := by
  have h := overlap_bound w.ok w.size w.level w.irr pq qc first last collapse
  have dim := overlap_lower pq qc first last w six
  omega

end CatLib.Frobenius.External.Chord.PacketTest
