/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 15:03:29 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketQuadraticTest

/-! # Simultaneous image constraints from each omitted motion -/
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

variable {W : Type} [AddCommGroup W] [Module ℂ W]

/-- Differences from the i-th motion, including its difference from the identity. -/
def centered (M : S → End ℂ W) (i j : S) : End ℂ W :=
  if j = i then M i else 1 + (M i - M j)

theorem centered_mem {i : S} {M : S → End ℂ W} (hi : i ∈ active p q) (v : W) :
    v ∈ intersection p q (centered M i) ↔ v ∈ LinearMap.range (M i - 1) ∧
      ∀ j ∈ active p q, j ≠ i → v ∈ LinearMap.range (M i - M j) := by
  simp only [active,Finset.mem_erase] at hi
  simp only [intersection,Submodule.mem_iInf]
  constructor
  · intro h
    refine ⟨by simpa [centered] using h i hi.2.1 hi.1,?_⟩
    intro j hj ne
    simp only [active,Finset.mem_erase] at hj
    simpa only [centered,ite_eq_right ne,add_sub_cancel_left] using h j hj.2.1 hj.1
  rintro ⟨a,d⟩ j jp jq
  by_cases e : j = i
  · simpa [centered,e] using a
  simpa only [centered,ite_eq_right e,add_sub_cancel_left] using d j (by simp [active,jp,jq]) e

theorem error_centered {i : S} {M : S → End ℂ W} (size : 5 ≤ S.card) (pq : p ≠ q)
    (hi : i ∈ active p q) {v : B} (hv : v ∈ errorSpace B p q i)
    (f : intertwining B p q M) : f.val v ∈ intersection p q (centered M i) := by
  have pre (j : S) : ∃ z : B, B.ρ (D i) z - z = v ∧
      (j ∈ active p q → j ≠ i → B.ρ (D j) z = z) := by
    obtain ⟨k,hk,h⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show ({i,j} : Finset S).card < (active p q).card from
        lt_of_le_of_lt Finset.card_le_two (by rw [active_card pq]; omega))
    simp only [active,Finset.mem_erase] at hk
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at h
    simp only [errorSpace,Submodule.mem_inf,Submodule.mem_iInf] at hv
    obtain ⟨z,hz,hit⟩ := hv.1.2 k h.1 hk.2.1 hk.1
    refine ⟨z,hit,?_⟩
    intro hj ji
    simp only [active,Finset.mem_erase] at hi
    exact (invariantsOn_iff B).mp hz _
      ⟨away_motion hi.2.1 hi.1 ji,away_motion hk.2.1 hk.1 (Ne.symm h.2)⟩
  apply (centered_mem hi _).mpr
  constructor
  · obtain ⟨z,rfl,_⟩ := pre i
    exact ⟨f.val z,by rw [LinearMap.sub_apply,End.one_apply,← f.property,map_sub]⟩
  intro j hj ji
  obtain ⟨z,hz,fix⟩ := pre j
  exact ⟨f.val z,by rw [LinearMap.sub_apply,← f.property,← f.property,fix hj ji,← map_sub,hz]⟩

theorem shift_centered {i : S} (M : S → End ℂ W) (hi : i ∈ active p q) :
    errorShift M p q i ≤ intersection p q (centered M i) := by
  rw [errorShift]
  intro x hx
  obtain ⟨v,hv,rfl⟩ := Submodule.mem_map.mp hx
  refine (centered_mem hi _).mpr ⟨⟨v,rfl⟩,fun j hj ji => ⟨v,?_⟩⟩
  simp only [Submodule.mem_iInf,LinearMap.mem_ker,LinearMap.sub_apply,End.one_apply,
    sub_eq_zero] at hv
  rw [LinearMap.sub_apply,LinearMap.sub_apply,End.one_apply,hv j (Finset.mem_erase.mpr ⟨ji,hj⟩)]


end CatLib.Frobenius.External.Chord.PacketTest
