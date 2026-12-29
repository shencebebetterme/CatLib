/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.OrdinaryResult

/-! # The ordinary input to the signed descent -/

@[expose] public section

namespace Papers.Rank4
open CatLib.RankFour

private theorem members_of_expected {s : CensusSummary} (h : expectedSummary s = true)
    (n : Parameters) : n ∈ ordinaryFieldCandidates ↔ n ∈ s.field := by
  simp only [expectedSummary, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨h.2 n,h.1.2 n⟩

private theorem mem_field {inputs : List Parameters} (n : Parameters) :
    n ∈ (summarize inputs).field ↔ n ∈ inputs ∧ noInvertible n = true ∧
      admissibleSquares n = true ∧ (factorQuartic (coefficients n.casimir)).all Factor.dNumber = true ∧
      admissibleField (factorQuartic (coefficients n.casimir)) = true := by
  simp [summarize, gramEntries_eq, and_assoc]
  intro _
  exact ⟨fun ⟨a,b,c,d⟩ => ⟨b,a,d,c⟩,fun ⟨a,b,c,d⟩ => ⟨b,a,d,c⟩⟩

/-- Membership in the list used by the signed search is equivalent to passing
the ordinary census and all its arithmetic filters. -/
theorem mem_ordinaryFieldCandidates (n : Parameters) :
    n ∈ ordinaryFieldCandidates ↔ OrdinaryCandidate 31 1000 n ∧ noInvertible n = true ∧
      admissibleSquares n = true ∧ (factorQuartic (coefficients n.casimir)).all Factor.dNumber = true ∧
      admissibleField (factorQuartic (coefficients n.casimir)) = true := by
  exact (members_of_expected ordinary_census_check n).trans
    ((mem_field n).trans (and_congr_left' (mem_ordinaryCensus 31 1000 n)))

end Papers.Rank4
