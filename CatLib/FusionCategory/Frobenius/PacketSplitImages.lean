/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 12:03:15 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketMiddle

/-! # Controlling partial intersections by the sum of the motion ranks -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {n r : ℕ} {S : Finset ℕ}
    {p q c : S} (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))
local notation "D" => packetStep (S := S) n r p q
local notation "N" => packet (n := n) r p q
local notation "T" => bothEnds (S := S) n r
open Defect
local notation "G" => orderedMoving (n := n) r 1 S

variable {W : Type} [AddCommGroup W] [Module ℂ W] {M : S → End ℂ W}

variable [FiniteDimensional ℂ W]

theorem split_image_sum {A J : Finset S} (sub : J ⊆ A) (ne : J.Nonempty)
    (F : S → Submodule ℂ W) (I H : Submodule ℂ W)
    (lo : ∀ j ∈ A, I ≤ F j) (hi : ∀ j ∈ J, H ≤ F j) :
    finrank ℂ ↥(A.sup F) + (A.card - J.card) * finrank ℂ I +
      (J.card - 1) * finrank ℂ H ≤ ∑ j ∈ A, finrank ℂ (F j) := by
  have bound := common_image_sum J F H hi
  have pos := Finset.card_pos.mpr ne
  have eq : (J.card - 1) * finrank ℂ H + finrank ℂ H = J.card * finrank ℂ H := by
    rw [← Nat.succ_mul,show (J.card - 1).succ = J.card by omega]
  have h := common_image_sum (A \ J) F I fun j hj => lo j (Finset.mem_sdiff.mp hj).1
  rw [Finset.card_sdiff_of_subset sub] at h
  have sum := Finset.sum_sdiff sub (f := fun j => finrank ℂ (F j))
  rcases (A \ J).eq_empty_or_nonempty with e|⟨k,hk⟩
  · have same := Finset.Subset.antisymm (Finset.sdiff_eq_empty_iff_subset.mp e) sub
    subst A
    rw [Nat.sub_self,zero_mul,add_zero]
    omega
  obtain ⟨j,hj⟩ := ne
  have le : I ≤ (A \ J).sup F ⊓ J.sup F :=
    le_inf ((lo k (Finset.mem_sdiff.mp hk).1).trans (Finset.le_sup hk))
      ((lo j (sub hj)).trans (Finset.le_sup hj))
  have dim := Submodule.finrank_mono le
  have add := Submodule.finrank_sup_add_finrank_inf_eq ((A \ J).sup F) (J.sup F)
  rw [← Finset.sup_union,Finset.sdiff_union_of_subset sub] at add
  omega

theorem partial_intersection_bound {A J : Finset S} (sub : J ⊆ A) (ne : J.Nonempty)
    (F : S → Submodule ℂ W) (I H : Submodule ℂ W)
    (lo : ∀ j ∈ A, I ≤ F j) (hi : ∀ j ∈ J, H ≤ F j)
    (top : A.sup F = ⊤) {d : ℕ} (lower : d ≤ finrank ℂ I)
    (small : (∑ j ∈ A, finrank ℂ (F j)) < finrank ℂ W + (A.card - 1) * d + (J.card - 1)) :
    finrank ℂ H ≤ d := by
  by_contra! big
  have h := split_image_sum sub ne F I H lo hi
  rw [top,finrank_top] at h
  apply small.not_ge
  apply le_trans _ h
  have pos := Finset.card_pos.mpr ne
  have card := Finset.card_le_card sub
  rw [show A.card - 1 = (A.card - J.card) + (J.card - 1) by omega,Nat.add_mul,
    ← add_assoc,add_assoc,← Nat.mul_succ]
  exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ lower) _)
    (Nat.mul_le_mul_left _ big)

end CatLib.Frobenius.External.Chord.PacketTest
