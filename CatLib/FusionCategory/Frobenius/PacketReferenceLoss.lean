/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 15:14:56 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketReference

/-! # The error of a missing row realizes the exchanged values -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {S : Finset ℕ} {p q i : S}
    {W : Type} [AddCommGroup W] [Module ℂ W] (M : S → End ℂ W)
local notation "A" => active p q
local notation "Z" => deletedValues p q M
local notation "C" => testValues M (active p q)
local notation "N" => centered M i

local notation "R" => rows M p q
local notation "P" => LinearMap.snd ℂ W W

def rowError (i : S) : (W × W) →ₗ[ℂ] W :=
  (M i - 1).comp (LinearMap.fst ℂ W W) - LinearMap.snd ℂ W W

theorem error_image (hi : i ∈ active p q) :
    (rows M p q {i}).map (rowError M i) = deletedValues p q (centered M i) := by
  ext v
  constructor
  · rintro ⟨⟨x,u⟩,h,rfl⟩
    exact centered_deleted M hi h.1 (fun k hk ne => h.2 k hk (by simpa using ne))
  intro hv
  obtain ⟨x,hx⟩ := (deleted_iff _).mp hv i hi
  let u := M i x - x - v
  have mem : u ∈ Z := by
    have e := centered_deleted (centered M i) hi hv hx
    rwa [centered_twice,centered_row,ite_eq_left rfl] at e
  refine ⟨(x,u),⟨mem,?_⟩,?_⟩
  · intro k hk ne
    simp only [Finset.mem_singleton] at ne
    have t := hx k hk ne
    rw [centered_row,ite_eq_right (show k ≠ i from ne)] at t
    change M k x - x = M i x - x - v
    rw [← t,sub_sub_cancel]
  change M i x - x - (M i x - x - v) = v
  rw [sub_sub_cancel]

theorem error_kernel (hi : i ∈ active p q) :
    rows M p q {i} ⊓ LinearMap.ker (rowError M i) = rows M p q ∅ := by
  ext z
  constructor
  · rintro ⟨h,e⟩
    refine ⟨h.1,fun j hj _ => ?_⟩
    by_cases ne : j = i
    · subst j; exact sub_eq_zero.mp (show M i z.1 - z.1 - z.2 = 0 from e)
    exact h.2 j hj (by simpa using ne)
  intro h
  exact ⟨⟨h.1,fun j hj _ => h.2 j hj (by simp)⟩,sub_eq_zero.mpr (h.2 i hi (by simp))⟩

theorem shift_image (i : S) :
    (rows M p q {i} ⊓ LinearMap.ker (LinearMap.snd ℂ W W)).map (rowError M i) =
      errorShift M p q i := by
  ext v
  constructor
  · rintro ⟨⟨x,u⟩,⟨h,e⟩,rfl⟩
    change u = 0 at e
    subst u
    refine ⟨x,rowFixed_mem.mpr (fun k hk =>
      h.2 k (Finset.mem_erase.mp hk).2 (by simpa using (Finset.mem_erase.mp hk).1)),?_⟩
    exact (sub_zero _).symm
  intro h
  obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp h
  refine ⟨(x,0),⟨⟨Submodule.zero_mem _,?_⟩,rfl⟩,sub_zero _⟩
  exact fun k hk ne => rowFixed_mem.mp hx k (Finset.mem_erase.mpr ⟨by simpa using ne,hk⟩)

variable [FiniteDimensional ℂ W]

omit [FiniteDimensional ℂ W] in
theorem dimension_map {E : Type} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
    (X : Submodule ℂ E) (L : E →ₗ[ℂ] W) :
    finrank ℂ (X.map L) + finrank ℂ ↥(X ⊓ LinearMap.ker L) = finrank ℂ X := by
  have h := (L.comp X.subtype).finrank_range_add_finrank_ker
  rw [LinearMap.range_comp,Submodule.range_subtype,LinearMap.ker_comp,
    ← Submodule.finrank_map_subtype_eq] at h
  have eq : ((LinearMap.ker L).comap X.subtype).map X.subtype = X ⊓ LinearMap.ker L := by
    ext v
    exact ⟨fun ⟨y,t,e⟩ => e ▸ (show y.val ∈ X ⊓ LinearMap.ker L from ⟨y.property,t⟩),
      fun t => ⟨⟨v,t.1⟩,t.2,rfl⟩⟩
  rwa [eq] at h

theorem reference_loss (hi : i ∈ active p q) :
    loss (centered M i) p q = loss M p q := by
  have h := dimension_map (R {i}) (rowError M i)
  rw [error_image M hi,error_kernel M hi] at h
  have t := dimension_map (R {i} ⊓ LinearMap.ker P) (rowError M i)
  rw [shift_image,inf_right_comm,error_kernel M hi] at t
  have e := row_count (R ∅)
  have a := row_count (R {i})
  rw [image_empty] at e
  rw [image_single M i hi] at a
  unfold loss
  rw [centered_global M hi]
  omega


end CatLib.Frobenius.External.Chord.PacketTest
