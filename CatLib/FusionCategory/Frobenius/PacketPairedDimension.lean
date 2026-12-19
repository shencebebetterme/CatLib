/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 15:27:04 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketPairedWeight

/-! # Dimension of every supported system of paired errors -/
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

def centeredPreimage (p q : S) : Submodule ℂ W :=
  ⨅ k ∈ active p q, (intersection p q (centered M k)).comap (M k - 1)

theorem paired_le_preimage (size : 3 ≤ (active p q).card) (J : Finset S) :
    pairedRows M p q J ≤ rowFixed M (active p q \ J) ⊓ centeredPreimage M p q := by
  intro x hx
  refine ⟨hx.1,?_⟩
  change x ∈ centeredPreimage M p q
  simp only [centeredPreimage,Submodule.mem_iInf,Submodule.mem_comap]
  exact fun k hk => portable_le_centered M size hk (((paired_iff M).mp hx).2 k hk)

variable [FiniteDimensional ℂ W]

theorem paired_dimension (hi : i ∈ active p q) (J : Finset S) (sub : J ⊆ active p q)
    (ne : J.Nonempty) :
    finrank ℂ (pairedRows M p q J) = (J.card - 1) * freedom M p q i +
      shiftSum M p q J + finrank ℂ (rowFixed M (active p q)) := by
  obtain ⟨k,hk⟩ := ne
  have h := paired_ranks M (sub hk) _ ((Finset.erase_subset k J).trans sub) (Finset.notMem_erase _ _)
  rw [Finset.insert_erase hk] at h
  have e (j : S) (hj : j ∈ J.erase k) :
      finrank ℂ (portable M p q j) = freedom M p q i + finrank ℂ (errorShift M p q j) := by
    have mem := sub (Finset.mem_of_mem_erase hj)
    rw [freedom_independent M hi mem,freedom_eq M mem]
  unfold shiftSum
  rw [h,Finset.sum_congr rfl e,Finset.sum_add_distrib,Finset.sum_const,
    smul_eq_mul,Finset.card_erase_of_mem hk,← Finset.sum_erase_add _ _ hk]
  omega

theorem paired_upper (size : 3 ≤ (active p q).card) (hi : i ∈ active p q)
    (J : Finset S) (sub : J ⊆ active p q) (ne : J.Nonempty) :
    (J.card - 1) * freedom M p q i + shiftSum M p q J + finrank ℂ (rowFixed M (active p q)) ≤
      finrank ℂ ↥(rowFixed M (active p q \ J) ⊓ centeredPreimage M p q) := by
  rw [← paired_dimension M hi J sub ne]
  exact Submodule.finrank_mono (paired_le_preimage M size J)

theorem paired_rank_shift (size : 3 ≤ (active p q).card) (hi : i ∈ active p q) :
    ((active p q).card - 2) * freedom M p q i + shiftSum M p q ((active p q).erase i) +
      finrank ℂ (rowFixed M (active p q)) + finrank ℂ (LinearMap.range (M i - 1)) ≤
        finrank ℂ W := by
  have ne : ((active p q).erase i).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem hi]
    omega
  have h := paired_dimension M hi _ (Finset.erase_subset i (active p q)) ne
  have sub : pairedRows M p q ((active p q).erase i) ≤ LinearMap.ker (M i - 1) :=
    fun _ hx => ((paired_iff M).mp hx).1 i hi (Finset.notMem_erase _ _)
  rw [Finset.card_erase_of_mem hi,Nat.sub_sub] at h
  rw [← h,add_comm]
  exact (Nat.add_le_add_left (Submodule.finrank_mono sub) _).trans_eq
    (M i - 1 : End ℂ W).finrank_range_add_finrank_ker


end CatLib.Frobenius.External.Chord.PacketTest
