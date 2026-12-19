/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 14:41:14 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.PacketWordRows

/-! # Selecting equations by strict drops of dimension -/
@[expose] public section
noncomputable section
namespace CatLib.Frobenius.External.Chord.PacketTest
open Sphere Disk.Cuts Boundary AffineImage groupCohomology TwistQuotient Module
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {V I : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- Even for an infinite family of constraints, at most the codimension
of their common solution space are needed. -/
theorem select_constraints (T : I → Submodule ℂ V) (U : Submodule ℂ V) :
    ∃ s : Finset I, U ⊓ (⨅ j ∈ s, T j) = U ⊓ (⨅ j, T j) ∧
      s.card + finrank ℂ ↥(U ⊓ (⨅ j, T j)) ≤ finrank ℂ U := by
  by_cases le : U ≤ ⨅ j, T j
  · exact ⟨∅,by simp [inf_eq_left.mpr le],by rw [Finset.card_empty,zero_add]; exact Submodule.finrank_mono inf_le_left⟩
  obtain ⟨j,hj⟩ : ∃ j, ¬ U ≤ T j := by
    by_contra! h
    exact le (le_iInf h)
  have drop := Submodule.finrank_lt_finrank_of_lt
    (show U ⊓ T j < U from lt_of_le_not_ge inf_le_left (fun h => hj (h.trans inf_le_right)))
  obtain ⟨s,hs,dim⟩ := select_constraints T (U ⊓ T j)
  have e : U ⊓ T j ⊓ (⨅ k, T k) = U ⊓ (⨅ k, T k) := by
    rw [inf_assoc,inf_eq_right.mpr (iInf_le T j)]
  rw [e] at hs dim
  refine ⟨insert j s,?_,?_⟩
  · rw [Finset.iInf_insert,← inf_assoc,hs]
  have := Finset.card_insert_le j s
  omega
termination_by finrank ℂ U

theorem select_system (T : I → Submodule ℂ V) :
    ∃ s : Finset I, (⨅ j ∈ s, T j) = (⨅ j, T j) ∧
      s.card + finrank ℂ ↥(⨅ j, T j) ≤ finrank ℂ V := by
  obtain ⟨s,h,le⟩ := select_constraints T ⊤
  rw [inf_eq_right.mpr le_top,inf_eq_right.mpr le_top] at h
  rw [inf_eq_right.mpr le_top,finrank_top] at le
  exact ⟨s,h,le⟩


end CatLib.Frobenius.External.Chord.PacketTest
