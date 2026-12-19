/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 15:09:23 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketRowExcess

/-! # Summing all independent contributions to the fixed spaces -/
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

variable {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (M : S → End ℂ W)

theorem shift_add (R : Finset S) {i : S} (hi : i ∈ R) :
    finrank ℂ (errorShift M p q i) + finrank ℂ (rowFixed M R) ≤
      finrank ℂ ↥(rowFixed M R ⊔ rowFixed M ((active p q).erase i)) := by
  let X := rowFixed M R ⊔ rowFixed M ((active p q).erase i)
  have left : errorShift M p q i ≤ X.map (M i - 1) :=
    Submodule.map_mono (show rowFixed M ((active p q).erase i) ≤ X from le_sup_right)
  have right : rowFixed M R ≤ X ⊓ LinearMap.ker (M i - 1) :=
    le_inf le_sup_left (fun _ h => rowFixed_mem.mp h i hi)
  exact (Nat.add_le_add (Submodule.finrank_mono left) (Submodule.finrank_mono right)).trans_eq
    (image_dimension X _)

variable {B} [FiniteDimensional ℂ B] (ok : S ⊆ Finset.Icc 1 n)
    (size : 5 ≤ S.card) (hr : 0 < r) (irr : B.ρ.IsIrreducible)
    (pq : Gap p q) (lift : CanLift B p q M)
include ok size hr irr pq lift

theorem mass_of_rows (J : Finset S) (sub : J ⊆ active p q) :
    (J.card - 1) * (finrank ℂ (invisible B) * finrank ℂ (intertwining B p q M)) +
      ∑ j ∈ J, finrank ℂ (errorShift M p q j) ≤
        finrank ℂ (rowFixed M (active p q \ J)) := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert i J hi ih =>
    have mem := sub (Finset.mem_insert_self _ _)
    have sub' : J ⊆ active p q := fun j hj => sub (Finset.mem_insert_of_mem hj)
    have er : (active p q).erase i = active p q \ insert i ∅ := by ext; simp [and_comm]
    rw [Finset.card_insert_of_notMem hi,Finset.sum_insert hi]
    rcases J.eq_empty_or_nonempty with e|⟨k,hk⟩
    · subst J
      simp only [Finset.card_empty,zero_add,Nat.sub_self,zero_mul,Finset.sum_empty,add_zero]
      rw [← er]
      exact Submodule.finrank_map_le (M i - 1 : End ℂ W) (rowFixed M ((active p q).erase i))
    let R := active p q \ J
    let V := (active p q).erase i
    have ir : i ∈ R := Finset.mem_sdiff.mpr ⟨mem,hi⟩
    have both : R ∪ V = active p q := by
      ext j
      simp only [R,V,Finset.mem_union,Finset.mem_sdiff,Finset.mem_erase]
      grind
    have joint : R ∩ V = active p q \ insert i J := by
      ext j
      simp only [R,V,Finset.mem_inter,Finset.mem_sdiff,Finset.mem_erase,Finset.mem_insert]
      tauto
    have strict : R ⊂ active p q :=
      ⟨Finset.sdiff_subset,fun h => (Finset.mem_sdiff.mp (h (sub' hk))).2 hk⟩
    have le := cover_rank ok size hr irr pq lift both strict (Finset.erase_ssubset mem)
    rw [joint] at le
    have step := shift_add (p := p) (q := q) M R ir
    have prev := ih sub'
    have pos := Finset.card_pos.mpr (show J.Nonempty from ⟨k,hk⟩)
    rw [Nat.add_sub_cancel,show J.card = J.card - 1 + 1 by omega,Nat.succ_mul]
    unfold R V at le
    unfold R at step
    omega


end CatLib.Frobenius.External.Chord.PacketTest
