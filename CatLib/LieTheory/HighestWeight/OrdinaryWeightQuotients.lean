/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 18:52:23 +08:00
-/
module

public import CatLib.LieTheory.HighestWeight.VermaModule
public import Mathlib.LinearAlgebra.DFinsupp
public import Mathlib.Algebra.Lie.Quotient

/-! # Ordinary weight spaces of submodules and quotients

Kirillov, Lemma 8.16. These statements allow an infinite-dimensional ambient module. -/

@[expose] public section

namespace CatLib.LieTheory
open LieModule
variable {K H V : Type*} [Field K] [LieRing H] [LieAlgebra K H] [LieRing.IsNilpotent H]
    [AddCommGroup V] [Module K V] [LieRingModule H V] [LieModule K H V]
private abbrev WS (V : Type*) [AddCommGroup V] [Module K V] [LieRingModule H V] [LieModule K H V]
    (χ : H → K) := (weightSpace V χ).toSubmodule

/-- Ordinary simultaneous eigenspaces of distinct weights are independent. -/
theorem ordinaryWeightSpaces_independent : iSupIndep (fun χ : H → K ↦ (weightSpace V χ).toSubmodule) :=
  (LieSubmodule.iSupIndep_toSubmodule.mpr (iSupIndep_genWeightSpace K H V)).mono
    fun χ ↦ weightSpace_le_genWeightSpace (M := V) χ

omit [LieRing.IsNilpotent H] in
/-- The quotient map sends a vector of weight `χ` to a vector of the same weight. -/
theorem quotient_weight_map_mem (N : LieSubmodule K H V) {χ : H → K} {v : V}
    (hv : v ∈ weightSpace V χ) :
    (LieSubmodule.Quotient.mk' N) v ∈ weightSpace (V ⧸ N) χ := by
  apply (mem_weightSpace ..).mpr
  intro h
  exact (LieSubmodule.Quotient.mk' N).map_smul (χ h) v ▸ congrArg (LieSubmodule.Quotient.mk' N) ((mem_weightSpace _ _).mp hv h)

/-- Each invariant subspace is spanned by its intersections with the ordinary weight spaces. -/
theorem submodule_iSup_ordinaryWeights (N : LieSubmodule K H V)
    (hw : ⨆ χ : H → K, (weightSpace V χ).toSubmodule = ⊤) :
    (⨆ χ : H → K, N.toSubmodule ⊓ (weightSpace V χ).toSubmodule) = N.toSubmodule := by
  classical
  apply (iSup_le fun _ ↦ inf_le_left).antisymm
  intro v hv
  obtain ⟨f, hf, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp (WS V) v).mp
    (by rw [show iSup (WS (K := K) (H := H) V) = ⊤ from hw]; trivial)
  let q := LieSubmodule.Quotient.mk' N
  have hsum' : ∑ χ ∈ f.support, q (f χ) = 0 := by
    rw [← map_sum]
    change q (f.sum fun _ x ↦ x) = 0
    exact hsum ▸ (LieSubmodule.Quotient.mk_eq_zero N).mpr hv
  have hz := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mp
    (ordinaryWeightSpaces_independent (K := K) (H := H) (V := V ⧸ N)) f.support (fun χ ↦ q (f χ))
    (fun χ _ ↦ quotient_weight_map_mem N (hf χ)) hsum'
  rw [← hsum]
  exact Submodule.sum_mem _ fun χ hχ ↦ (le_iSup (fun ψ ↦ N.toSubmodule ⊓ WS V ψ) χ)
    ⟨(LieSubmodule.Quotient.mk_eq_zero N).mp (hz χ hχ), hf χ⟩

/-- Every ordinary weight vector in a quotient lifts to one of its own weight. -/
theorem quotient_ordinaryWeightSpace_eq_map (N : LieSubmodule K H V)
    (hw : ⨆ χ : H → K, (weightSpace V χ).toSubmodule = ⊤) (μ : H → K) :
    (weightSpace (V ⧸ N) μ).toSubmodule =
      (weightSpace V μ).toSubmodule.map (LieSubmodule.Quotient.mk' N).toLinearMap := by
  classical
  let q := LieSubmodule.Quotient.mk' N
  apply le_antisymm _ (by rintro _ ⟨v, hv, rfl⟩; exact quotient_weight_map_mem N hv)
  intro v hv
  obtain ⟨a, rfl⟩ := LieSubmodule.Quotient.surjective_mk' N v
  obtain ⟨f, hf, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp (WS V) a).mp
    (by rw [show iSup (WS (K := K) (H := H) V) = ⊤ from hw]; trivial)
  let s := insert μ f.support
  have hs : ∑ χ ∈ s, q (f χ) = q a := by
    rw [← map_sum]
    apply congrArg q
    calc ∑ χ ∈ s, f χ = ∑ χ ∈ f.support, f χ :=
           (Finset.sum_subset (Finset.subset_insert μ f.support)
             (fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi)).symm
         _ = a := hsum
  have uniq := (iSupIndep_iff_finsetSum_eq_imp_eq _).mp
    (ordinaryWeightSpaces_independent (K := K) (H := H) (V := V ⧸ N)) s (fun χ ↦ q (f χ))
    (fun χ ↦ if χ = μ then q a else 0) (fun χ _ ↦ ⟨quotient_weight_map_mem N (hf χ),
      by
        by_cases he : χ = μ
        · subst χ; simpa [q] using hv
        · simp [he]⟩)
    (by simpa [s] using hs)
  exact ⟨f μ, hf μ, by simpa [q] using uniq μ (Finset.mem_insert_self ..)⟩

/-- The ordinary weight spaces span the quotient whenever they span the original module. -/
theorem quotient_ordinaryWeights_span (N : LieSubmodule K H V)
    (hw : ⨆ χ : H → K, (weightSpace V χ).toSubmodule = ⊤) :
    (⨆ χ : H → K, (weightSpace (V ⧸ N) χ).toSubmodule) = ⊤ := by
  simp only [quotient_ordinaryWeightSpace_eq_map N hw, ← Submodule.map_iSup, hw, Submodule.map_top]
  exact LinearMap.range_eq_top.mpr (LieSubmodule.Quotient.surjective_mk' N)

/-- Finite-dimensionality of an individual weight space passes to all quotients. -/
theorem quotient_ordinaryWeightSpace_finite (N : LieSubmodule K H V)
    (hw : ⨆ χ : H → K, (weightSpace V χ).toSubmodule = ⊤) (μ : H → K)
    [FiniteDimensional K (weightSpace V μ)] : FiniteDimensional K (weightSpace (V ⧸ N) μ) := by
  change Module.Finite K (weightSpace (V ⧸ N) μ).toSubmodule
  rw [quotient_ordinaryWeightSpace_eq_map N hw]
  have : Module.Finite K (weightSpace V μ).toSubmodule := inferInstanceAs (Module.Finite K (weightSpace V μ))
  infer_instance
end CatLib.LieTheory
