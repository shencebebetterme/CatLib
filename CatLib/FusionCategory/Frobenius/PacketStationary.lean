/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 13:56:46 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketSlices

/-! # Common partial values give independent directions in the homogeneous system -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {n r : ℕ} {S : Finset ℕ}
    {l p q c : S} (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))
local notation "D" => packetStep (S := S) n r p q
local notation "N" => packet (n := n) r p q
local notation "T" => bothEnds (S := S) n r
open Defect



variable {W : Type} [AddCommGroup W] [Module ℂ W]

variable [FiniteDimensional ℂ W] (M : S → End ℂ W) (H : Submodule ℂ W) (a : S)
local notation "Y" => slice M H p q a
local notation "A" => (M a - 1)

/-- The homogeneous system after deleting the rows in J. -/
def stationary (p q : S) (J : Finset S) := slice M H p q a J ⊓ LinearMap.ker A

local notation "K" => stationary M H a p q

omit [FiniteDimensional ℂ W] in
theorem slice_mono {J J' : Finset S} (le : J ⊆ J') : Y J ≤ Y J' := by
  intro v hv
  obtain ⟨h,u⟩ := (mem_slice M H).mp hv
  exact (mem_slice M H).mpr ⟨h,fun i hi out => u i hi (fun t => out (le t))⟩

/-- Each additional deletion gives both its one-row freedom and the
dimension of any common excess in the two images. -/
theorem stationary_count (J : Finset S) (k : ℕ)
    (lower : ∀ i ∈ J, ∀ j ∈ J, i ≠ j →
      finrank ℂ (Y ∅) + k ≤ finrank ℂ ↥((Y {i}).map A ⊓ (Y {j}).map A)) :
    (∑ j ∈ J, finrank ℂ (K {j})) + (J.card - 1)*k ≤ finrank ℂ (K J) := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert j J hj ih =>
    rcases J.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
    · simp
    have prev := ih fun d hd t ht =>
      lower d (Finset.mem_insert_of_mem hd) t (Finset.mem_insert_of_mem ht)
    have inter : Y J ⊓ Y {j} ≤ Y ∅ := by
      intro v hv
      obtain ⟨h,u⟩ := (mem_slice M H).mp hv.1
      have t := ((mem_slice M H).mp hv.2).2
      refine (mem_slice M H).mpr ⟨h,fun s hs _ => ?_⟩
      by_cases e : s = j
      · subst s; exact u j hs hj
      exact t s hs (by simpa using e)
    have inc : Y J ⊔ Y {j} ≤ Y (insert j J) :=
      sup_le (slice_mono M H a (Finset.subset_insert _ _)) (slice_mono M H a (by simp))
    have gap : finrank ℂ (Y ∅) + k ≤ finrank ℂ ↥((Y J).map A ⊓ (Y {j}).map A) :=
      (lower i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_self _ _)
        (by rintro rfl; contradiction)).trans (Submodule.finrank_mono
          (inf_le_inf_right _ (Submodule.map_mono (slice_mono M H a (by simpa using hi)))))
    have low := Submodule.finrank_mono inter
    have high := Submodule.finrank_mono (inf_le_inf_right (LinearMap.ker A) inc)
    have f := Submodule.finrank_sup_add_finrank_inf_eq (Y J) (Y {j})
    have g := Submodule.finrank_sup_add_finrank_inf_eq ((Y J).map A) ((Y {j}).map A)
    have e := slice_dim (Y J ⊔ Y {j}) A
    rw [Submodule.map_sup] at e
    have h := slice_dim (Y J) A
    have t := slice_dim (Y {j}) A
    have pos := Finset.card_pos.mpr (show J.Nonempty from ⟨i,hi⟩)
    have step : (J.card-1)*k + k = J.card*k := by rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel pos]
    rw [Finset.sum_insert hj,Finset.card_insert_of_notMem hj,Nat.add_sub_cancel]
    unfold stationary at *
    omega

end CatLib.Frobenius.External.Chord.PacketTest
