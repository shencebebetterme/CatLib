/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 15:24:05 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketPencil

/-! # Transport of residuals supported on two rows -/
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

/-- A displacement which can be paired with any other active row. -/
def portable (p q i : S) : Submodule ℂ W :=
  ⨅ j ∈ (active p q).erase i,
    (rowFixed M (((active p q).erase i).erase j)).map (M i - 1)

theorem portable_iff {v : W} : v ∈ portable M p q i ↔
    ∀ j ∈ active p q, j ≠ i → ∃ x : W, M i x - x = v ∧
      ∀ k ∈ active p q, k ≠ i → k ≠ j → M k x - x = 0 := by
  simp only [portable,Submodule.mem_iInf,Submodule.mem_map,Finset.mem_erase,rowFixed_mem,
    LinearMap.sub_apply,End.one_apply]
  constructor
  · intro h j hj ji
    obtain ⟨x,hx,e⟩ := h j ⟨ji,hj⟩
    exact ⟨x,e,fun k hk ki kj => hx k ⟨kj,ki,hk⟩⟩
  intro h j hj
  obtain ⟨x,e,hx⟩ := h j hj.2 hj.1
  exact ⟨x,fun k hk => hx k hk.2.2 hk.2.1 hk.1,e⟩

theorem shift_portable : errorShift M p q i ≤ portable M p q i := by
  rintro v ⟨x,h,rfl⟩
  exact (portable_iff M).mpr fun j _ _ => ⟨x,rfl,fun k hk ki _ =>
    rowFixed_mem.mp h k (Finset.mem_erase.mpr ⟨ki,hk⟩)⟩

theorem transport_portable {j : S} (_hi : i ∈ active p q) (hj : j ∈ active p q)
    (ji : j ≠ i) {x : W} (h : M i x - x ∈ portable M p q i)
    (off : ∀ k ∈ active p q, k ≠ i → k ≠ j → M k x - x = 0) :
    M j x - x ∈ portable M p q j := by
  apply (portable_iff M).mpr
  intro l hl lj
  by_cases e : l = i
  · subst l
    exact ⟨x,rfl,fun k hk kj ki => off k hk ki kj⟩
  obtain ⟨y,ey,hy⟩ := (portable_iff M).mp h l hl e
  refine ⟨x-y,?_,?_⟩
  · rw [map_sub,sub_sub_sub_comm,hy j hj ji lj.symm,sub_zero]
  intro k hk kj kl
  rw [map_sub,sub_sub_sub_comm]
  by_cases ki : k = i
  · rw [ki,ey,sub_self]
  rw [off k hk ki kj,hy k hk ki kl,sub_zero]

theorem portable_le_centered (size : 3 ≤ (active p q).card) (hi : i ∈ active p q) :
    portable M p q i ≤ intersection p q (centered M i) := by
  intro v hv
  apply (centered_mem hi v).mpr
  have pre (j : S) : ∃ x, M i x - x = v ∧ (j ∈ active p q → j ≠ i → M j x - x = 0) := by
    obtain ⟨k,hk,ne⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show ({i,j} : Finset S).card < (active p q).card from lt_of_le_of_lt Finset.card_le_two size)
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at ne
    obtain ⟨x,h,hx⟩ := (portable_iff M).mp hv k hk ne.1
    exact ⟨x,h,fun hj ji => hx j hj ji (Ne.symm ne.2)⟩
  constructor
  · obtain ⟨x,rfl,_⟩ := pre i
    exact ⟨x,rfl⟩
  intro j hj ji
  obtain ⟨x,rfl,hx⟩ := pre j
  exact ⟨x,by rw [LinearMap.sub_apply,sub_eq_zero.mp (hx hj ji)]⟩


end CatLib.Frobenius.External.Chord.PacketTest
