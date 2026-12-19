/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 15:28:05 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketAdjusted
public import CatLib.FusionCategory.Frobenius.PacketPairedDimension

/-! # Comparing simultaneous deletion and two-row displacement -/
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

theorem centered_deleted_portable (hi : i ∈ active p q) :
    deletedValues p q (centered M i) ≤ portable M p q i := by
  intro v hv
  simp only [deletedValues,Submodule.mem_iInf] at hv
  apply (portable_iff M).mpr
  intro j hj ji
  obtain ⟨x,hx⟩ := hv j hj
  have e := hx i (Finset.mem_erase.mpr ⟨ji.symm,hi⟩)
  rw [centered_row,ite_eq_left rfl] at e
  refine ⟨x,e,?_⟩
  intro k hk ki kj
  have h := hx k (Finset.mem_erase.mpr ⟨kj,hk⟩)
  rw [centered_row,ite_eq_right ki,e] at h
  exact sub_eq_self.mp h

variable [FiniteDimensional ℂ W]

theorem loss_le_freedom (hi : i ∈ active p q) :
    loss M p q ≤ freedom M p q i := by
  have h := Submodule.finrank_mono (centered_deleted_portable M hi)
  rw [← loss_eq,reference_loss M hi,centered_global M hi,← freedom_eq M hi] at h
  exact Nat.le_of_add_le_add_right h

theorem paired_combined (size : 3 ≤ (active p q).card) (top : total p q M = ⊤)
    (hi : i ∈ active p q) :
    let m := (active p q).card
    m * (m - 2) * freedom M p q i + m * finrank ℂ (rowFixed M (active p q)) +
      (m - 1) * (finrank ℂ (intersection p q M) + shiftSum M p q (active p q)) ≤
        (m - 1) * finrank ℂ W := by
  refine sum_motion_ranks M size top _ _ ?_
  intro j hj
  rw [freedom_independent M hi hj]
  exact paired_rank_shift M size hj

/-- An excess of two-row displacements over the deletion loss contributes
even when the intersection of the original motion images is minimal. -/
theorem paired_adjusted (size : 3 ≤ (active p q).card) (top : total p q M = ⊤)
    (hi : i ∈ active p q) :
    let m := (active p q).card
    m * (m - 2) * freedom M p q i + m * finrank ℂ (rowFixed M (active p q)) +
      (m - 1) * (loss M p q + adjustmentCount M p q) ≤ (m - 1) * finrank ℂ W := by
  have h := Submodule.finrank_mono (deleted_le_common M size)
  rw [← loss_eq] at h
  intro m
  refine le_trans ?_ (paired_combined M size top hi)
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  unfold adjustmentCount
  rw [← add_assoc]
  exact Nat.add_le_add_right h _


end CatLib.Frobenius.External.Chord.PacketTest
