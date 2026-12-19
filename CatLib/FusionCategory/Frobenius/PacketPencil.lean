/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 15:22:39 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketProjectedRows

/-! # Common images and pairwise differences of packet motions -/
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

def commonRanges (p q : S) : Submodule ℂ W :=
  intersection p q M ⊓ ⨅ i ∈ active p q, intersection p q (centered M i)

def pairSpace (p q : S) : Submodule ℂ W :=
  (⨅ i ∈ active p q, (intersection p q M ⊔ intersection p q (centered M i)).comap (M i - 1)) ⊓
    ⨅ i ∈ active p q, ⨅ j ∈ active p q,
      (intersection p q (centered M i) ⊔ intersection p q (centered M j)).comap (M i - M j)

theorem deleted_le_common (size : 3 ≤ (active p q).card) :
    deletedValues p q M ≤ intersection p q M :=
  le_iInf fun j => le_iInf fun jp => le_iInf fun jq =>
    values_in_range M size j (by simp [active,jp,jq])

theorem shared_le_common (size : 3 ≤ (active p q).card) :
    sharedErrors M p q ≤ commonRanges M p q := by
  intro u hu
  simp only [sharedErrors,commonRanges,Submodule.mem_inf,Submodule.mem_iInf] at *
  exact ⟨deleted_le_common M size hu.1,fun i hi => deleted_le_common _ size (hu.2 i hi)⟩

theorem projected_le_pairs (size : 3 ≤ (active p q).card) :
    projectedRows M p q ≤ pairSpace M p q := by
  intro x hx
  obtain ⟨u,hu,h⟩ := (projected_iff M).mp hx
  have v (i : S) (hi : i ∈ active p q) := deleted_le_common (centered M i) size (h i hi)
  simp only [pairSpace,Submodule.mem_inf,Submodule.mem_iInf,Submodule.mem_comap]
  constructor
  · intro i hi
    exact Submodule.mem_sup.mpr ⟨u,deleted_le_common M size hu,_,v i hi,by
      rw [LinearMap.sub_apply,End.one_apply]; abel⟩
  intro i hi j hj
  exact Submodule.mem_sup.mpr ⟨_,v i hi,_,Submodule.neg_mem _ (v j hj),by
    rw [LinearMap.sub_apply]; abel⟩

variable [FiniteDimensional ℂ W]

theorem pair_bound (size : 3 ≤ (active p q).card) :
    (active p q).card * loss M p q +
      (finrank ℂ (testValues M (active p q)) + shiftSum M p q (active p q)) ≤
      finrank ℂ (pairSpace M p q) + finrank ℂ (commonRanges M p q) := by
  have base : finrank ℂ C ≤ finrank ℂ (rows M p q ∅) := by
    rw [row_count,image_empty]
    exact Nat.le_add_right _ _
  have h := Nat.add_le_add (Submodule.finrank_mono (projected_le_pairs M size))
    (Submodule.finrank_mono (shared_le_common M size))
  rw [projected_dimension] at h
  omega


end CatLib.Frobenius.External.Chord.PacketTest
