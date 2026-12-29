/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.OrdinaryCorrectness
public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.FieldTest
public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.SearchResult
public meta import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.OrdinarySearch
public meta import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.FieldTest
public meta import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.SearchResult

/-! # Ordinary census counts and the 41 inputs of the signed census -/

@[expose] public section

namespace Papers.Rank4

open CatLib.RankFour

structure CensusSummary where
  total : ℕ
  noInvertible : ℕ
  admissible : ℕ
  dNumbers : ℕ
  field : List Parameters
  deriving Inhabited

def noInvertible (p : Parameters) : Bool :=
  decide (¬ (p.a=0 ∧ p.b=0 ∧ p.c=0) ∧ ¬ (p.d=0 ∧ p.g=0 ∧ p.h=0) ∧
    ¬ (p.f=0 ∧ p.i=0 ∧ p.j=0))

def summarize (inputs : List Parameters) : CensusSummary :=
  let noInv := inputs.filter noInvertible
  let squares := noInv.filter admissibleSquares
  let factors := squares.map fun p => (p, factorQuartic (coefficients (gramEntries p)))
  let d := factors.filter fun x => x.2.all Factor.dNumber
  ⟨inputs.length,noInv.length,squares.length,d.length,(d.filter (fun x => admissibleField x.2)).map Prod.fst⟩

/-- Compare the field-test output by membership, allowing arbitrary search order. -/
def expectedSummary (s : CensusSummary) : Bool :=
  decide (s.total = 1642 ∧ s.noInvertible = 1259 ∧ s.admissible = 905 ∧ s.dNumbers = 71 ∧
    s.field.length = 41) &&
    s.field.all (fun n => decide (n ∈ ordinaryFieldCandidates)) &&
    ordinaryFieldCandidates.all (fun n => decide (n ∈ s.field))

/-- The bounded ordinary census of Proposition 12.2. Each candidate is
generated from the coefficient bound and the strict dimension cutoff. -/
theorem ordinary_census_check : expectedSummary (summarize (ordinaryCensus 31 1000)) = true := by
  native_decide

end Papers.Rank4
