/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:25:12 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketErrorRank

/-! # Simultaneous tests on the action of the intersection subgroup -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {n r : ℕ} {S : Finset ℕ}
    {p q i : S} (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))
local notation "D" => packetStep (S := S) n r p q
local notation "N" => packet (n := n) r p q
local notation "T" => bothEnds (S := S) n r
open Defect
local notation "G" => orderedMoving (n := n) r 1 S
local notation "O" => away (S := S) n r i
local notation "H" => seam (S := S) n r p q i
local notation "A" => commutant B p q

local notation "steps" => (fun j : S => B.ρ (D j))
local notation "J" => errorShift steps p q i

theorem error_action (norm : (N).Normal) (g : H) (f : A) (v : B)
    (hv : v ∈ errorSpace B p q i) :
    (packetAction B p q norm g.val f).val v = B.ρ g.val (f.val v) := by
  have h := seamFixed_iff.mp hv.1.1 g.val g.property
  have e := B.ρ.inv_self_apply g.val v
  rw [h] at e
  change B.ρ g.val (f.val (B.ρ g.val⁻¹ v)) = _
  rw [e]

def seamMaps (p q i : S) (norm : (packet n r p q).Normal) : Submodule ℂ (commutant B p q) :=
  ⨅ g : seam n r p q i, LinearMap.ker (packetAction B p q norm g.val - 1)

theorem evaluates_fixed (norm : (N).Normal) (f : seamMaps B p q i norm)
    (v : B) (hv : v ∈ errorSpace B p q i) : f.val.val v ∈ seamFixed B p q i := by
  rw [seamFixed_iff]
  intro g hg
  have h := f.property
  simp only [seamMaps,Submodule.mem_iInf,LinearMap.mem_ker,LinearMap.sub_apply,
    End.one_apply,sub_eq_zero] at h
  rw [← error_action B norm ⟨g,hg⟩ f.val v hv,h ⟨g,hg⟩]

variable {B} [FiniteDimensional ℂ B] (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card)
    (hr : 0 < r) (irr : B.ρ.IsIrreducible) (pq : Gap p q) (hi : i ∈ active p q)
include ok size hr irr pq hi

theorem seam_rank (norm : (N).Normal) :
    finrank ℂ (invisible B) * finrank ℂ (seamMaps B p q i norm) ≤
      finrank ℂ ((seamFixed B p q i).map (J).mkQ) := by
  let : (N).Normal := norm
  have ss : (part B N).IsSemisimpleRepresentation := normal_restriction B.ρ N inferInstance
  exact error_rank (M := steps) ok size hr irr pq hi (canLift_of_semisimple (part B N) ss)
    (seamMaps B p q i norm) _ (fun v hv f => evaluates_fixed B norm f v hv)

/-- The operators on the two representations may be any pair compatible
with all evaluations. No finite-order condition on the operators is required. -/
theorem error_operator_rank (F : End ℂ A) (P : End ℂ B)
    (eq : ∀ f : A, ∀ v ∈ errorSpace B p q i, (F f).val v = P (f.val v)) :
    finrank ℂ (invisible B) * finrank ℂ (LinearMap.range F) ≤
      finrank ℂ ((LinearMap.range P).map (J).mkQ) := by
  let : (N).Normal := packet_normal ok pq hr
  have ss : (part B N).IsSemisimpleRepresentation := normal_restriction B.ρ N inferInstance
  apply error_rank (M := steps) ok size hr irr pq hi (canLift_of_semisimple (part B N) ss)
  rintro v hv ⟨_,f,rfl⟩
  exact ⟨f.val v,(eq f v hv).symm⟩


end CatLib.Frobenius.External.Chord.PacketTest
