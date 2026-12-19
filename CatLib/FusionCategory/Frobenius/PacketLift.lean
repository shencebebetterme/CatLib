/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 12:09:10 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketFamily
public import CatLib.FusionCategory.Frobenius.PacketSurjection

/-! # Lifting packet coboundaries into the combined image -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {n r : ℕ} {S : Finset ℕ}
    {p q : S} (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))
local notation "D" => packetStep (S := S) n r p q
local notation "N" => packet (n := n) r p q
variable {W : Type} [AddCommGroup W] [Module ℂ W]


variable {B}

/-- Projecting a primitive equivariantly onto the sum of the images
works for a semisimple target of any multiplicity. -/
theorem canLift_of_semisimple (T : Representation ℂ N W)
    (ss : T.IsSemisimpleRepresentation) :
    CanLift B p q (fun i => T ⟨_,motion_mem i⟩) := by
  intro ι _ f _ v hv
  have commute (g : N) (y : ι → B) :
      T g (aggregate f y) = aggregate f (fun i => B.ρ g.val (y i)) := by
    change T g (∑ i, (f i).val (y i)) = ∑ i, (f i).val (B.ρ g.val (y i))
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => (on_packet T (f i) g (y i)).symm
  let R : Subrepresentation T := {
    toSubmodule := LinearMap.range (aggregate f)
    apply_mem_toSubmodule := by
      rintro g _ ⟨y,rfl⟩
      exact ⟨_,(commute g y).symm⟩ }
  obtain ⟨π,fix,eq⟩ := Constituent.split ss R
  obtain ⟨z,hz⟩ := (π v).property
  refine ⟨z,fun j hj => ?_⟩
  let g : N := ⟨_,motion_mem j⟩
  let u : R.toSubmodule := ⟨T g v - v,hv j hj⟩
  have h : π (T g v - v) = u := fix u
  rw [map_sub,eq] at h
  rw [hz]
  exact congrArg Subtype.val h

end CatLib.Frobenius.External.Chord.PacketTest
