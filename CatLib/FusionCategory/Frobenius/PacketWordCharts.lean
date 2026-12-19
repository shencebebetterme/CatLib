/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:38:18 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketWord

/-! # Reading a cocycle in two fixed affine charts -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {n r : ℕ} {S : Finset ℕ}
    {i : S} (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))
local notation "T" => bothEnds (S := S) n r
open Defect
local notation "G" => orderedMoving (n := n) r 1 S
local notation "O" => away (S := S) n r i
local notation "F" => incident (S := S) n r i

def shiftOrigin (b : cocycles₁ B) (y : B) : cocycles₁ B :=
  ⟨fun g => b g - (B.ρ g y - y),(mem_cocycles₁_iff _).mpr fun g h => by
    rw [map_mul B.ρ,End.mul_apply,(mem_cocycles₁_iff b).mp b.property,map_sub,map_sub]
    abel⟩

theorem shift_class (b : cocycles₁ B) (y : B) : H1π B (shiftOrigin B b y) = H1π B b := by
  rw [← sub_eq_zero,← map_sub,H1π_eq_zero_iff]
  refine ⟨-y,funext fun g => ?_⟩
  symm
  change b g - (B.ρ g y - y) - b g = B.ρ g (-y) - -y
  rw [map_neg]
  abel

variable {B} {b : cocycles₁ B} {x y v : B}

theorem shift_fixed {K : Subgroup G} (a : K ≤ fixesNegative b x) (y : B) :
    K ≤ fixesNegative (shiftOrigin B b y) (x-y) := by
  intro g hg
  have e : B.ρ g x - x = b g := a hg
  change B.ρ g (x-y) - (x-y) = b g - (B.ρ g y - y)
  rw [map_sub,sub_sub_sub_comm,e]

theorem offset_eq (a : O ≤ fixesNegative b v) (d : F ≤ fixesNegative b 0)
    (t : ↥S × ↥S × Bool) : offset B i t v = b (letter n r t) := by
  unfold offset
  split
  · rename_i h
    have m : T t.1 t.2.1 ∈ F := by
      rcases h with h|h
      · rw [h]; exact incident_twist _
      rw [h,both_swap]
      exact incident_twist _
    have e : letter n r t ∈ F := by unfold letter; split; exact m; exact (F).inv_mem m
    have eq : B.ρ _ 0 - 0 = b (letter n r t) := d e
    simpa only [map_zero,sub_zero,LinearMap.zero_apply] using eq
  rename_i h
  have m : T t.1 t.2.1 ∈ O := away_twist (not_or.mp h).1 (not_or.mp h).2
  apply a
  unfold letter
  split
  · exact m
  exact (O).inv_mem m

theorem period_eq (a : O ≤ fixesNegative b v) (d : F ≤ fixesNegative b 0)
    (w : ChordWord S) : periodMap B i w v = b (endpoint n r w) := by
  induction w with
  | nil => simp [periodMap,endpoint]
  | cons t w ih =>
    rw [periodMap,endpoint_cons,LinearMap.add_apply,End.mul_apply,ih,offset_eq a d,
      (mem_cocycles₁_iff b).mp b.property]

theorem charts_of_period (e : ∀ w : ChordWord S, periodMap B i w v = b (endpoint n r w)) :
    O ≤ fixesNegative b v ∧ F ≤ fixesNegative b 0 := by
  constructor
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨j,k,ji,ki,rfl⟩
    change B.ρ _ v - v = b _
    simpa [endpoint,periodMap,letter,offset,ji,ki] using e [(j,k,true)]
  apply (Subgroup.closure_le _).mpr
  rintro _ ⟨j,rfl⟩
  change B.ρ _ 0 - 0 = b _
  simpa [endpoint,periodMap,letter,offset] using e [(i,j,true)]


end CatLib.Frobenius.External.Chord.PacketTest
