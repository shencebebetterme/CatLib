/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 15:16:10 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketAdmissibleRows

/-! # Counting the error contribution at every omitted index -/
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

variable [FiniteDimensional ℂ W]

theorem count_all_shifts (J : Finset S) (sub : J ⊆ active p q) :
    finrank ℂ (rows M p q ∅) + J.card * loss M p q + shiftSum M p q J ≤
      finrank ℂ (rows M p q J) := by
  rw [← compatible_dimension M J sub]
  exact Submodule.finrank_mono inf_le_left

theorem fixed_loss (J : Finset S) (sub : J ⊆ active p q) :
    J.card * loss M p q + shiftSum M p q J ≤
      loss M p q + finrank ℂ (rowFixed M (active p q \ J)) := by
  let L := rows M p q J
  let P := LinearMap.snd ℂ W W
  let X := L ⊓ LinearMap.ker P
  let F := LinearMap.fst ℂ W W
  have ker : X ⊓ LinearMap.ker F = ⊥ := by
    apply bot_unique
    exact fun z h => Prod.ext (show z.1 = 0 from h.2) (show z.2 = 0 from h.1.2)
  have fst : X.map F ≤ rowFixed M (active p q \ J) := by
    rintro _ ⟨z,h,rfl⟩
    apply rowFixed_mem.mpr
    intro j hj
    obtain ⟨m,t⟩ := Finset.mem_sdiff.mp hj
    exact (h.1.2 j m t).trans (show z.2 = 0 from h.2)
  have dim := dimension_map X F
  rw [ker,finrank_bot,add_zero] at dim
  have snd : L.map P ≤ Z := by rintro _ ⟨z,h,rfl⟩; exact h.1
  have upper := (row_count L).trans_le (Nat.add_le_add (Submodule.finrank_mono snd)
    (dim.symm.trans_le (Submodule.finrank_mono fst)))
  have lower := count_all_shifts M J sub
  have base : finrank ℂ C ≤ finrank ℂ (rows M p q ∅) := by
    rw [row_count,image_empty]
    omega
  have eq := loss_eq M (p := p) (q := q)
  unfold L at upper
  omega

theorem row_rank_shift (size : 3 ≤ (active p q).card) (hi : i ∈ active p q) :
    ((active p q).card - 2) * loss M p q + shiftSum M p q ((active p q).erase i) +
      finrank ℂ (LinearMap.range (M i - 1)) ≤ finrank ℂ W := by
  have h := fixed_loss M _ (Finset.erase_subset i (active p q))
  have sub : rowFixed M (active p q \ (active p q).erase i) ≤ LinearMap.ker (M i - 1) :=
    fun _ t => rowFixed_mem.mp t i (by simp [hi])
  rw [Finset.card_erase_of_mem hi,show (active p q).card - 1 =
    (active p q).card - 2 + 1 by omega,Nat.succ_mul] at h
  have := Submodule.finrank_mono sub
  have := (M i - 1).finrank_range_add_finrank_ker
  omega


end CatLib.Frobenius.External.Chord.PacketTest
