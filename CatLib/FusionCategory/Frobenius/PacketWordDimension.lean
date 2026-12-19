/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:42:47 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketWordClass

/-! # Exact dimension of the space of normalized word parameters -/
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

theorem adjustments_le (i : S) : adjustments B i ≤ wordParameters B i := by
  intro v hv
  obtain ⟨u,hu,z,hz,rfl⟩ := Submodule.mem_sup.mp hv
  let b : cocycles₁ B := ⟨fun g => B.ρ g z - z,(mem_cocycles₁_iff _).mpr fun g h => by
    rw [map_mul,End.mul_apply,map_sub]; abel⟩
  have a : away n r i ≤ fixesNegative b (u+z) := by
    intro g hg
    change B.ρ g (u+z) - (u+z) = B.ρ g z - z
    rw [map_add,(invariantsOn_iff B).mp hu g hg,add_sub_add_left_eq_sub]
  have d : incident n r i ≤ fixesNegative b 0 := by
    intro g hg
    change B.ρ g 0 - 0 = B.ρ g z - z
    rw [(invariantsOn_iff B).mp hz g hg,map_zero,sub_self,sub_self]
  obtain ⟨x,hx,_⟩ := write_period a d (fun _ => ⟨z,fun _ => rfl⟩)
  exact hx ▸ x.property

theorem kernel_wordClass (i : S) :
    (LinearMap.ker (wordClass B i)).map (wordParameters B i).subtype = adjustments B i := by
  ext v
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨w,h,rfl⟩
    exact (wordClass_zero B w).mp h
  intro h
  let w : wordParameters B i := ⟨v,adjustments_le B i h⟩
  exact ⟨w,(wordClass_zero B w).mpr h,rfl⟩

theorem word_dimension [FiniteDimensional ℂ B] (ok : S ⊆ Finset.Icc 1 n)
    (size : 5 ≤ S.card) (hr : 0 < r) (i : S) :
    finrank ℂ (invisible B) + finrank ℂ (adjustments B i) = finrank ℂ (wordParameters B i) := by
  have onto := wordClass_onto B ok size hr i
  let : FiniteDimensional ℂ (invisible B) := Module.Finite.of_surjective _ onto
  have h := (wordClass B i).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto,finrank_top] at h
  rw [← kernel_wordClass,Submodule.finrank_map_subtype_eq]
  exact h

theorem equal_parameters_iff (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card)
    (hr : 0 < r) (i : S) :
    wordParameters B i = adjustments B i ↔
      JointOn (fun f : OrderedFace n S => (f.cut r).subtype) B := by
  rw [word_detection_iff B ok size hr i]
  exact ⟨fun h => h.le,fun h => le_antisymm h (adjustments_le B i)⟩


end CatLib.Frobenius.External.Chord.PacketTest
