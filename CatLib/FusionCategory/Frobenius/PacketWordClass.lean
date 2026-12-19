/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:40:57 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketWordDescent

/-! # Exact recovery of boundary cohomology from one vector -/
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

def wordClass (i : S) : wordParameters B i →ₗ[ℂ] invisible B where
  toFun v := ⟨H1π B (readCocycle B i v),(invisible_iff B _).mpr (read_local v)⟩
  map_add' v u := Subtype.ext (by
    change H1π B (readCocycle B i (v+u)) = _ + _
    rw [map_add,map_add])
  map_smul' a v := Subtype.ext (by
    change H1π B (readCocycle B i (a • v)) = a • _
    rw [map_smul,map_smul])

theorem wordClass_zero (v : wordParameters B i) :
    wordClass B i v = 0 ↔ v.val ∈ adjustments B i := by
  obtain ⟨a,d⟩ := charts_of_period (read_period v)
  have e := glue_iff a d
  rw [sub_zero] at e
  exact ⟨fun h => e.mpr (congrArg Subtype.val h),fun h => Subtype.ext (e.mp h)⟩

theorem normalize_local (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card) (hr : 0 < r)
    (i : S) (b : cocycles₁ B) (loc : Local B b) :
    ∃ v : wordParameters B i, H1π B (readCocycle B i v) = H1π B b := by
  obtain ⟨x,hx⟩ := loc.primitive ok size i
  obtain ⟨y,hy⟩ := local_incident_primitive ok size hr loc i
  have a : away n r i ≤ fixesNegative b x := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨j,k,ji,ki,rfl⟩
    exact hx j k ji ki
  have d := shift_fixed hy y
  rw [sub_self] at d
  have mem : Local B (shiftOrigin B b y) := by
    rw [← invisible_iff,shift_class]
    exact (invisible_iff B _).mpr loc
  obtain ⟨v,_,h⟩ := write_period (shift_fixed a y) d mem
  exact ⟨v,by rw [h,shift_class]⟩

theorem wordClass_onto (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card) (hr : 0 < r)
    (i : S) : Function.Surjective (wordClass B i) := by
  rintro ⟨x,hx⟩
  obtain ⟨b,rfl⟩ := H1π_onto B x
  obtain ⟨v,hv⟩ := normalize_local B ok size hr i b ((invisible_iff B b).mp hx)
  exact ⟨v,Subtype.ext hv⟩

theorem word_detection_iff (ok : S ⊆ Finset.Icc 1 n) (size : 5 ≤ S.card) (hr : 0 < r)
    (i : S) : JointOn (fun f : OrderedFace n S => (f.cut r).subtype) B ↔
      wordParameters B i ≤ adjustments B i := by
  constructor
  · intro joint v hv
    let t : wordParameters B i := ⟨v,hv⟩
    exact (wordClass_zero B t).mp (Subtype.ext (joint _ (read_local t)))
  intro le b loc
  obtain ⟨v,hv⟩ := normalize_local B ok size hr i b loc
  rw [← hv]
  exact congrArg Subtype.val ((wordClass_zero B v).mpr (le v.property))


end CatLib.Frobenius.External.Chord.PacketTest
