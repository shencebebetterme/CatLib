/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 11:33:54 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketMultiplicity

/-! # Numerical restrictions on every packet constituent -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {n r : ℕ} {S : Finset ℕ}
    {p q : S} (B : Rep.{0} ℂ (orderedMoving (n := n) r 1 S))
local notation "D" => packetStep (S := S) n r p q
local notation "N" => packet (n := n) r p q
variable {W : Type} [AddCommGroup W] [Module ℂ W]


variable {B} {b : cocycles₁ B} {x : S → B}
    [FiniteDimensional ℂ B] (w : WindowWitness B b x) (gap : CyclicGap p q)
    [FiniteDimensional ℂ W] (M : S → End ℂ W)

theorem omit_card {i : S} (ip : i ≠ p) (iq : i ≠ q) (pq : p ≠ q) :
    (((Finset.univ.erase p).erase q).erase i).card = S.card - 3 := by
  rw [Finset.card_erase_of_mem (by simp [ip,iq]),Finset.card_erase_of_mem (by simp [pq.symm]),
    Finset.card_erase_of_mem (Finset.mem_univ p),Finset.card_univ,Fintype.card_coe]
  omega

include w gap
theorem bound :
    (S.card - 3) * finrank ℂ (intertwining B p q M) ≤ finrank ℂ W := by
  obtain ⟨c,_,hc⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({p,q} : Finset S).card < Finset.univ.card by
      rw [Finset.card_univ,Fintype.card_coe]
      exact lt_of_le_of_lt Finset.card_le_two (lt_of_lt_of_le (by decide) w.size))
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hc
  let A := ((Finset.univ.erase p).erase q).erase c
  have h := localized w gap hc.1 hc.2 A (by simp [A]) (by simp [A]) (by simp [A]) M
  rw [show A.card = _ from omit_card hc.1 hc.2 gap.ne] at h
  exact h.trans (Submodule.finrank_le _)

theorem motion_bounds {i : S} (ip : i ≠ p) (iq : i ≠ q) :
    let d := finrank ℂ (intertwining B p q M)
    d ≤ finrank ℂ (LinearMap.range (M i - 1)) ∧
    (S.card - 4) * d + finrank ℂ (LinearMap.range (M i - 1)) ≤ finrank ℂ W := by
  obtain ⟨c,_,hc⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({p,q,i} : Finset S).card < Finset.univ.card by
      rw [Finset.card_univ,Fintype.card_coe]
      exact lt_of_le_of_lt Finset.card_le_three (lt_of_lt_of_le (by decide) w.size))
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hc
  let H := intertwining B p q M
  let P := M i - 1
  let E : H →ₗ[ℂ] W := {
    toFun f := f.val (x i - x c)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  constructor
  · let F := P.rangeRestrict.comp E
    have inj : Function.Injective F := by
      apply (injective_iff_map_eq_zero _).mpr
      intro f hf
      have h : (M i - 1) (f.val (x i - x c)) = 0 := congrArg Subtype.val hf
      rw [evaluation w hc.1 hc.2.1 i (Ne.symm hc.2.2)] at h
      exact cyclic w gap i ip iq f h
    exact LinearMap.finrank_le_finrank_of_injective inj
  let A := (((Finset.univ.erase p).erase q).erase i).erase c
  have sub : fixedOutside M A c ≤ LinearMap.ker P := by
    intro u hu
    exact (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp
      ((Submodule.mem_iInf _).mp hu i) (by simp [A])) (Ne.symm hc.2.2)
  have h := (localized w gap hc.1 hc.2.1 A (by simp [A]) (by simp [A])
    (by simp [A]) M).trans (Submodule.finrank_mono sub)
  have card : A.card = S.card - 4 := by
    unfold A
    rw [Finset.card_erase_of_mem (by simp [hc.1,hc.2.1,hc.2.2]),
      omit_card ip iq gap.ne]
    omega
  rw [card] at h
  rw [add_comm]
  exact (Nat.add_le_add_left h _).trans_eq P.finrank_range_add_finrank_ker

end CatLib.Frobenius.External.Chord.PacketTest
