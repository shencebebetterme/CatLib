/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 15:22:07 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketRelativeRank

/-! # All reference choices in the packet dimension estimate -/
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

theorem centered_total_le (hi : i ∈ active p q) :
    total p q (centered M i) ≤ total p q M := by
  have mem (j : S) (hj : j ∈ active p q) (v : W) :
      M j v - v ∈ total p q M := by
    simp only [active,Finset.mem_erase] at hj
    exact image_le M hj.2.1 hj.1 ⟨v,rfl⟩
  apply Finset.sup_le
  rintro j hj _ ⟨v,rfl⟩
  rw [LinearMap.sub_apply,End.one_apply,centered_row]
  split
  · exact mem i hi v
  exact Submodule.sub_mem _ (mem i hi v) (mem j hj v)

theorem centered_total (hi : i ∈ active p q) :
    total p q (centered M i) = total p q M := by
  have h := centered_total_le (centered M i) hi
  rw [centered_twice] at h
  exact le_antisymm (centered_total_le M hi) h

def adjustmentCount (p q : S) :=
  finrank ℂ (testValues M (active p q)) + shiftSum M p q (active p q)

theorem centered_count (hi : i ∈ active p q) :
    adjustmentCount (centered M i) p q = adjustmentCount M p q := by
  unfold adjustmentCount
  rw [centered_global M hi,centered_sum M hi]
  unfold shiftSum
  rw [← Finset.add_sum_erase (active p q) _ hi,add_left_comm]

variable [FiniteDimensional ℂ W]

theorem adjusted_bound (size : 3 ≤ (active p q).card) (top : total p q M = ⊤) :
    let m := (active p q).card
    (m * (m - 1) - 1) * loss M p q + (m - 1) * adjustmentCount M p q ≤
      (m - 1) * finrank ℂ W := by
  intro m
  have le : Z ≤ intersection p q M :=
    le_iInf fun j => le_iInf fun jp => le_iInf fun jq =>
      values_in_range M size j (by simp [active,jp,jq])
  have h := Submodule.finrank_mono le
  rw [← loss_eq] at h
  have eq : m * (m - 1) - 1 = m * (m - 2) + (m - 1) := by
    have := show 3 ≤ m from size
    conv => lhs; rw [show m - 1 = (m - 2) + 1 by omega,Nat.mul_add,Nat.mul_one]
    omega
  rw [eq,Nat.add_mul,add_assoc,← Nat.mul_add]
  apply le_trans _ (combined_bound M size top)
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  unfold adjustmentCount
  rw [← add_assoc]
  exact Nat.add_le_add_right h _


end CatLib.Frobenius.External.Chord.PacketTest
