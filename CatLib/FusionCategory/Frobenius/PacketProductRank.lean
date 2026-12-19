/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:10:17 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketCrossingFixed

/-! # Counting the directions moved by one factor of a fixed product -/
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

theorem crossing_rank [FiniteDimensional ℂ B] (l p q c : S) :
    finrank ℂ (crossingValues B l p q c) + finrank ℂ (jointFixed B l p q c) =
      finrank ℂ (productFixed B l p q c) := by
  let H := productFixed B l p q c
  let F := (changeMap B p c).comp H.subtype
  have image : LinearMap.range F = crossingValues B l p q c := by
    ext v
    exact ⟨fun ⟨x,h⟩ => ⟨x.val,x.property,h⟩,fun ⟨x,h,e⟩ => ⟨⟨x,h⟩,e⟩⟩
  have ker : (LinearMap.ker F).map H.subtype = jointFixed B l p q c := by
    ext v
    constructor
    · rintro ⟨x,h,rfl⟩
      have a : B.ρ (T p c) x.val = x.val := sub_eq_zero.mp h
      have b : B.ρ (T l q * T p c) x.val = x.val := sub_eq_zero.mp x.property.2
      rw [map_mul,End.mul_apply,a,both_swap n r l q] at b
      exact ⟨⟨x.property.1,h⟩,sub_eq_zero.mpr b⟩
    intro h
    have a : B.ρ (T p c) v = v := sub_eq_zero.mp h.1.2
    have b : B.ρ (T q l) v = v := sub_eq_zero.mp h.2
    have fix : B.ρ (T l q * T p c) v = v := by
      rw [map_mul,End.mul_apply,a,both_swap n r l q,b]
    exact ⟨⟨v,h.1.1,sub_eq_zero.mpr fix⟩,h.1.2,rfl⟩
  rw [← image,← ker,Submodule.finrank_map_subtype_eq,F.finrank_range_add_finrank_ker]

end CatLib.Frobenius.External.Chord.PacketTest
