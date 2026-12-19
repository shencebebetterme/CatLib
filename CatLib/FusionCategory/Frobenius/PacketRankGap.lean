/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 11:48:20 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketEquations

/-! # A rank gap between the simultaneous system and its one-row deletions -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {n r : ℕ} {S : Finset ℕ}
    {p q : S} (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))

open Defect

variable [FiniteDimensional ℂ B] (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card)
    (hr : 0 < r) (irr : B.ρ.IsIrreducible)
    (pq : Gap p q) {c : S} (qc : Gap q c) (first : ∀ i : S, p ≤ i)

include ok size hr irr pq qc first

/-- Simultaneous constant values modulo globally realizable ones have
room for every class in the kernel of boundary restriction. -/
theorem rank_gap :
    finrank ℂ (allValues B p q) + finrank ℂ (invisible B) ≤
      finrank ℂ (localValues B p q) := by
  let := Defect.finite B ok size hr irr
  obtain ⟨s⟩ := hasSection B
  let A := compatible s p q
  let P := (LinearMap.snd ℂ B (invisible B)).comp A.subtype
  let Q := (LinearMap.fst ℂ B (invisible B)).comp A.subtype
  have inj : Function.Injective (Q.codRestrict (localValues B p q) (into_local s ok size)) := by
    intro u v e
    exact fst_inj s ok size hr irr pq (congrArg Subtype.val e)
  have upper := LinearMap.finrank_le_finrank_of_injective inj
  let inc : allValues B p q →ₗ[ℂ] LinearMap.ker P := {
    toFun u := ⟨⟨(u.val,0),by
      obtain ⟨v,hv⟩ := u.property
      refine ⟨v,fun i hi => ?_⟩
      change B.ρ _ v - v = u.val + s.lift 0 _
      rw [hv i hi,map_zero]
      exact (add_zero _).symm⟩,rfl⟩
    map_add' _ _ := Subtype.ext (Subtype.ext (Prod.ext rfl (zero_add _).symm))
    map_smul' _ _ := Subtype.ext (Subtype.ext (Prod.ext rfl (smul_zero _).symm)) }
  have inc_inj : Function.Injective inc := by
    intro u v h
    exact Subtype.ext (congrArg (fun t : LinearMap.ker P => t.val.val.1) h)
  have lo := LinearMap.finrank_le_finrank_of_injective inc_inj
  have eq := P.finrank_range_add_finrank_ker
  have onto : Function.Surjective P := snd_onto s ok size hr irr pq qc first
  rw [LinearMap.range_eq_top.mpr onto,finrank_top] at eq
  omega

theorem detect_equations (same : localValues B p q ≤ allValues B p q) :
    JointOn (fun f : OrderedFace n S => (f.cut r).subtype) B := by
  let := Defect.finite B ok size hr irr
  intro b hb
  by_contra bad
  have nz : invisible B ≠ ⊥ := by
    intro h
    have mem := (invisible_iff B b).mpr hb
    rw [h,Submodule.mem_bot] at mem
    exact bad mem
  have pos : 0 < finrank ℂ (invisible B) := Submodule.one_le_finrank_iff.mpr nz
  have h := rank_gap B ok size hr irr pq qc first
  have k := Submodule.finrank_mono same
  omega

def StrictValues : Prop :=
  ∀ p q c : S, Gap p q → Gap q c → (∀ i : S, p ≤ i) →
    allValues B p q < localValues B p q

omit pq qc first in
theorem strict_values (ne : invisible B ≠ ⊥) : StrictValues B := by
  intro a j k aj jk start
  refine lt_iff_le_not_ge.mpr ⟨values_le B, fun le => ne (eq_bot_iff.mpr ?_)⟩
  intro u hu
  obtain ⟨b,rfl⟩ := H1π_onto B u
  exact detect_equations B ok size hr irr aj jk start le b ((invisible_iff B b).mp hu)

end CatLib.Frobenius.External.Chord.PacketTest
