/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 15:26:23 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketPairedRank

/-! # Bounding undetected classes by the space of paired displacements -/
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

variable {W : Type} [AddCommGroup W] [Module ℂ W] {M : S → End ℂ W} {i : S}

theorem error_portable (hi : i ∈ active p q) {v : B} (hv : v ∈ errorSpace B p q i)
    (f : intertwining B p q M) : f.val v ∈ portable M p q i := by
  apply (portable_iff M).mpr
  intro j hj ji
  simp only [active,Finset.mem_erase] at hi hj
  simp only [errorSpace,Submodule.mem_inf,Submodule.mem_iInf] at hv
  obtain ⟨x,hx,hit⟩ := hv.1.2 j ji hj.2.1 hj.1
  refine ⟨f.val x,?_,?_⟩
  · rw [← f.property,← map_sub,← hit]
    rfl
  intro k hk ki kj
  simp only [active,Finset.mem_erase] at hk
  have e := (invariantsOn_iff B).mp hx _
    ⟨away_motion hi.2.1 hi.1 ki,away_motion hj.2.1 hj.1 kj⟩
  rw [← f.property,e,sub_self]

variable {B} [FiniteDimensional ℂ B] (ok : S ⊆ Finset.Icc 1 n)
    (size : 5 ≤ S.card) (hr : 0 < r) (irr : B.ρ.IsIrreducible) (pq : Gap p q)
include ok size hr irr pq

theorem freedom_bound [FiniteDimensional ℂ W] (hi : i ∈ active p q)
    (lift : CanLift B p q M) :
    finrank ℂ (invisible B) * finrank ℂ (intertwining B p q M) ≤ freedom M p q i := by
  have h := error_rank ok size hr irr pq hi lift ⊤ (portable M p q i)
    (fun _ hv f => error_portable B hi hv f.val)
  rw [finrank_top] at h
  have d := quotient_dimension (portable M p q i) _ (shift_portable M)
  unfold freedom
  omega

theorem weighted_loss (qc : Gap q c) (first : ∀ j : S, p ≤ j)
    (U : Subrepresentation (part B N)) :
    let M := matrices B p q U
    finrank ℂ (invisible B) * finrank ℂ (intertwining B p q M) ≤ loss M p q := by
  have h := bound_of_lift ok size hr irr pq qc first (lift_inside ok hr irr pq U)
  rw [← loss_eq] at h
  exact Nat.le_of_add_le_add_right h


end CatLib.Frobenius.External.Chord.PacketTest
