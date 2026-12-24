/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-24 11:56:56 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketTargetRank

/-! # Common targets for overlapping intervals of packet motions -/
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

/-- On a proper interval these are actual common targets. On all active
rows one deletes a single mark, with a new primitive for each deletion. -/
def intervalValues (M : S → End ℂ W) (A J : Finset S) : Submodule ℂ W :=
  ⨅ k ∈ A, testValues M (J.erase k)

def chainValues (M : S → End ℂ W) (A : Finset S) :
    Finset S → List S → Submodule ℂ W
  | J, [] => intervalValues M A J
  | J, x::L => intervalValues M A (J.filter (· ≤ x)) ⊓
      (chainValues M A (J.filter (x ≤ ·)) L).map (M x)

theorem interval_proper {A J : Finset S} (sub : J ⊂ A) :
    intervalValues M A J = testValues M J := by
  obtain ⟨k,hk,out⟩ := Finset.exists_of_ssubset sub
  apply le_antisymm
  · have le : intervalValues M A J ≤ testValues M (J.erase k) :=
      iInf_le_of_le k (iInf_le_of_le hk le_rfl)
    rwa [Finset.erase_eq_of_notMem out] at le
  refine le_iInf fun i => le_iInf fun _ => ?_
  rintro _ ⟨x,h⟩
  exact ⟨x,fun j hj => h j (Finset.mem_of_mem_erase hj)⟩

theorem interval_range {A J : Finset S} (card : 2 ≤ A.card)
    {j : S} (hj : j ∈ J) : intervalValues M A J ≤ LinearMap.range (M j - 1) := by
  obtain ⟨k,hk,ne⟩ := Finset.exists_mem_ne card j
  have le : intervalValues M A J ≤ testValues M (J.erase k) :=
    iInf_le_of_le k (iInf_le_of_le hk le_rfl)
  intro u hu
  obtain ⟨v,hv⟩ := le hu
  exact ⟨v,hv j (Finset.mem_erase.mpr ⟨ne.symm,hj⟩)⟩

theorem interval_map {V : Type} [AddCommGroup V] [Module ℂ V] {R : S → End ℂ V}
    {u : V} {A J K : Finset S} (h : u ∈ intervalValues R A J) (sub : K ⊆ J)
    (f : V →ₗ[ℂ] W) (hf : ∀ j ∈ K, ∀ v, f (R j v) = M j (f v)) :
    f u ∈ intervalValues M A K := by
  simp only [intervalValues,Submodule.mem_iInf] at h ⊢
  intro k hk
  obtain ⟨v,hv⟩ := h k hk
  refine ⟨f v,fun j hj => ?_⟩
  obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hj
  rw [← hf j mem,← map_sub,hv j (Finset.mem_erase.mpr ⟨ne,sub mem⟩)]

end CatLib.Frobenius.External.Chord.PacketTest
