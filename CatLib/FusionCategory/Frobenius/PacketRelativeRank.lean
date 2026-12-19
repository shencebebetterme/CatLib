/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 15:19:57 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketCombinedRank

/-! # Dimensions after changing the reference motion -/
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

theorem centered_error_shift (hi : i ∈ active p q) {j : S} (_hj : j ∈ active p q)
    (ne : j ≠ i) : errorShift (centered M i) p q j = errorShift M p q j := by
  have eq : rowFixed (centered M i) ((active p q).erase j) = rowFixed M ((active p q).erase j) := by
    ext x
    rw [rowFixed_mem,rowFixed_mem]
    have mem := Finset.mem_erase.mpr ⟨ne.symm,hi⟩
    constructor
    · intro h k hk
      have e := h i mem
      rw [centered_row,ite_eq_left rfl] at e
      by_cases same : k = i
      · rwa [same]
      have m := h k hk
      rw [centered_row,ite_eq_right same,e,zero_sub,neg_eq_zero] at m
      exact m
    intro h k hk
    rw [centered_row,h i mem,h k hk,sub_zero,ite_self]
  change (rowFixed (centered M i) ((active p q).erase j)).map _ =
    (rowFixed M ((active p q).erase j)).map _
  rw [eq]
  have diff (x : W) (h : x ∈ rowFixed M ((active p q).erase j)) :
      (centered M i j - 1) x = -(M j - 1 : End ℂ W) x := by
    rw [LinearMap.sub_apply,End.one_apply,centered_row,ite_eq_right ne,
      rowFixed_mem.mp h i (Finset.mem_erase.mpr ⟨ne.symm,hi⟩),zero_sub]
    rfl
  ext v
  constructor
  · rintro ⟨x,h,rfl⟩
    exact ⟨-x,Submodule.neg_mem _ h,by rw [map_neg,diff x h]⟩
  rintro ⟨x,h,rfl⟩
  exact ⟨-x,Submodule.neg_mem _ h,by rw [map_neg,diff x h,neg_neg]⟩

theorem centered_sum (hi : i ∈ active p q) :
    shiftSum (centered M i) p q (active p q) =
      finrank ℂ (testValues M (active p q)) + shiftSum M p q ((active p q).erase i) := by
  unfold shiftSum
  rw [← Finset.add_sum_erase _ _ hi,← centered_global (centered M i) hi,centered_twice]
  congr 1
  exact Finset.sum_congr rfl fun j hj => congrArg (fun X : Submodule ℂ W => finrank ℂ X)
    (centered_error_shift M hi (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1)

variable [FiniteDimensional ℂ W]

theorem relative_rank (size : 3 ≤ (active p q).card)
    (hi : i ∈ active p q) {j : S} (hj : j ∈ active p q) (ne : j ≠ i) :
    ((active p q).card - 2) * loss M p q + finrank ℂ (testValues M (active p q)) +
        shiftSum M p q (((active p q).erase j).erase i) +
        finrank ℂ (LinearMap.range (M i - M j)) ≤ finrank ℂ W := by
  have h := row_rank_shift (centered M i) size hj
  have e : centered M i j - 1 = M i - M j := by
    rw [centered,ite_eq_right ne,add_sub_cancel_left]
  have eq : shiftSum (centered M i) p q ((active p q).erase j) =
      finrank ℂ (testValues M (active p q)) + shiftSum M p q (((active p q).erase j).erase i) := by
    unfold shiftSum
    rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨ne.symm,hi⟩ : i ∈ (active p q).erase j),
      ← centered_global (centered M i) hi,centered_twice]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨ki,m⟩ := Finset.mem_erase.mp hk
    rw [centered_error_shift M hi (Finset.mem_erase.mp m).2 ki]
  rwa [reference_loss M hi,e,eq,← add_assoc] at h


end CatLib.Frobenius.External.Chord.PacketTest
