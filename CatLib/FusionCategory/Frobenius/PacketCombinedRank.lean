/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 15:16:49 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketAllShifts

/-! # Simultaneous dimension costs for all local adjustments -/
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

theorem common_image_sum {ι : Type} (J : Finset ι) (F : ι → Submodule ℂ W)
    (Y : Submodule ℂ W) (le : ∀ j ∈ J, Y ≤ F j) :
    finrank ℂ ↥(J.sup F) + J.card * finrank ℂ Y ≤
      finrank ℂ Y + ∑ j ∈ J, finrank ℂ (F j) := by
  induction J using Finset.induction_on with
  | empty => rw [Finset.sup_empty]; simp
  | @insert j J out ih =>
    rw [Finset.sup_insert,Finset.card_insert_of_notMem out,Nat.succ_mul,Finset.sum_insert out]
    rcases J.eq_empty_or_nonempty with e|⟨k,hk⟩
    · subst J; rw [Finset.sup_empty,sup_eq_left.mpr bot_le]; simp [add_comm]
    have sub : Y ≤ F j ⊓ J.sup F :=
      le_inf (le j (by simp)) ((le k (Finset.mem_insert_of_mem hk)).trans (Finset.le_sup hk))
    have := Submodule.finrank_mono sub
    have prev := ih (fun i hi => le i (Finset.mem_insert_of_mem hi))
    have := Submodule.finrank_sup_add_finrank_inf_eq (F j) (J.sup F)
    omega

private theorem combine {m d h z s u t : ℕ} (size : 3 ≤ m)
    (lo : d + m * z ≤ z + u)
    (hi : m * ((m - 2) * h + s + t) + u ≤ m * d + s) :
    m * (m - 2) * h + m * t + (m - 1) * (z + s) ≤ (m - 1) * d := by
  have a (x : ℕ) : (m - 1) * x + x = m * x := by
    rw [← Nat.succ_mul,show (m - 1).succ = m by omega]
  rw [Nat.mul_add,Nat.mul_assoc]
  rw [Nat.mul_add,Nat.mul_add] at hi
  have := a z
  have := a s
  have := a d
  omega

theorem sum_motion_ranks (size : 3 ≤ (active p q).card) (top : total p q M = ⊤)
    (k t : ℕ) (localBound : ∀ j ∈ active p q,
      ((active p q).card - 2) * k + shiftSum M p q ((active p q).erase j) +
        t + finrank ℂ (LinearMap.range (M j - 1)) ≤ finrank ℂ W) :
    let m := (active p q).card
    m * (m - 2) * k + m * t + (m - 1) *
        (finrank ℂ (intersection p q M) + shiftSum M p q (active p q)) ≤
      (m - 1) * finrank ℂ W := by
  intro m
  let F (j : S) := LinearMap.range (M j - 1)
  let s (j : S) := finrank ℂ (errorShift M p q j)
  have le (j) (hj : j ∈ active p q) : intersection p q M ≤ F j := by
    simp only [active,Finset.mem_erase] at hj
    exact iInf_le_of_le j (iInf_le_of_le hj.2.1 (iInf_le_of_le hj.1 le_rfl))
  have lo := common_image_sum (active p q) F (intersection p q M) le
  change (active p q).sup F = ⊤ at top
  rw [top,finrank_top] at lo
  let K := (m - 2) * k + shiftSum M p q (active p q) + t
  have point (j) (hj : j ∈ active p q) :
      K + finrank ℂ (F j) ≤ finrank ℂ W + s j := by
    have h := localBound j hj
    unfold K m s F shiftSum at *
    rw [← Finset.sum_erase_add _ _ hj]
    omega
  have hi := Finset.sum_le_sum point
  rw [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,Finset.sum_add_distrib,Finset.sum_const,
    smul_eq_mul] at hi
  exact combine size lo hi


theorem combined_bound (size : 3 ≤ (active p q).card) (top : total p q M = ⊤) :
    let m := (active p q).card
    m * (m - 2) * loss M p q + (m - 1) *
        (finrank ℂ (intersection p q M) + shiftSum M p q (active p q)) ≤
      (m - 1) * finrank ℂ W := by
  simpa only [Nat.mul_zero,add_zero] using
    sum_motion_ranks M size top (loss M p q) 0 (fun j hj => by
      rw [add_zero]
      exact row_rank_shift M size hj)


end CatLib.Frobenius.External.Chord.PacketTest
