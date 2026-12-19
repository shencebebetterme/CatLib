/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 15:25:22 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketPairedRows

/-! # The number of independent displacements is independent of the free row -/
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

theorem single_rank (hi : i ∈ active p q) :
    finrank ℂ (pairedRows M p q {i}) =
      finrank ℂ (errorShift M p q i) + finrank ℂ (rowFixed M (active p q)) := by
  let X := rowFixed M ((active p q).erase i)
  have ker : X ⊓ LinearMap.ker (M i - 1) = rowFixed M (active p q) := by
    ext x
    simp only [X,Submodule.mem_inf,rowFixed_mem,LinearMap.mem_ker,LinearMap.sub_apply,
      End.one_apply,Finset.mem_erase]
    constructor
    · rintro ⟨f,e⟩ k hk
      by_cases ki : k = i
      · rwa [ki]
      exact f k ⟨ki,hk⟩
    exact fun f => ⟨fun k hk => f k hk.2,f i hi⟩
  have h := dimension_map X (M i - 1)
  rw [ker] at h
  rw [paired_singleton M hi]
  exact h.symm

theorem paired_ranks (hi : i ∈ active p q)
    (J : Finset S) (sub : J ⊆ active p q) (out : i ∉ J) :
    finrank ℂ (pairedRows M p q (insert i J)) =
      (∑ j ∈ J, finrank ℂ (portable M p q j)) +
        (finrank ℂ (errorShift M p q i) + finrank ℂ (rowFixed M (active p q))) := by
  induction J using Finset.induction_on with
  | empty => simpa using single_rank M hi
  | @insert j J hj ih =>
    have mem := sub (Finset.mem_insert_self _ _)
    have sub' : J ⊆ active p q := fun _ h => sub (Finset.mem_insert_of_mem h)
    simp only [Finset.mem_insert,not_or] at out
    have free : j ∉ insert i J := by simp [Ne.symm out.1,hj]
    have inside : insert i J ⊆ active p q := Finset.insert_subset hi sub'
    rw [Finset.insert_comm,← dimension_map _ (M j - 1 : End ℂ W),paired_kernel M mem _ free,
      paired_image M mem inside free (Finset.insert_nonempty _ _),ih sub' out.2,
      Finset.sum_insert hj,add_assoc]

def freedom (p q i : S) : ℕ :=
  finrank ℂ (portable M p q i) - finrank ℂ (errorShift M p q i)

theorem freedom_eq (_hi : i ∈ active p q) :
    freedom M p q i + finrank ℂ (errorShift M p q i) = finrank ℂ (portable M p q i) :=
  Nat.sub_add_cancel (Submodule.finrank_mono (shift_portable M))

theorem paired_full (hi : i ∈ active p q) :
    finrank ℂ (pairedRows M p q (active p q)) + freedom M p q i =
      (∑ j ∈ active p q, finrank ℂ (portable M p q j)) + finrank ℂ (rowFixed M (active p q)) := by
  have h := paired_ranks M hi _ (Finset.erase_subset i (active p q)) (Finset.notMem_erase _ _)
  rw [Finset.insert_erase hi] at h
  rw [h,← Finset.sum_erase_add _ _ hi,← freedom_eq M hi]
  omega

theorem freedom_independent (hi : i ∈ active p q) {j : S} (hj : j ∈ active p q) :
    freedom M p q i = freedom M p q j :=
  Nat.add_left_cancel ((paired_full M hi).trans (paired_full M hj).symm)


end CatLib.Frobenius.External.Chord.PacketTest
