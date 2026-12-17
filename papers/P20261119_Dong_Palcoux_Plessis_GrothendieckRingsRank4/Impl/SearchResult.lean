/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.SearchCorrectness
public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.NormTest
public meta import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.SearchAlgorithm
public meta import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.NormTest

/-! # Finite computations for Proposition 12.2 of hexagon:2611.00645v1

`ordinaryFieldCandidates` is the list of 41 ordinary inputs after the field
test in the source's supplementary census. The signed enumeration starts
from the ten ordinary entries and independently recomputes the signed lifts,
Casimir polynomials, and norm tests.
-/

@[expose] public section

namespace Papers.Rank4

open CatLib.RankFour

def ordinaryFieldCandidates : List Parameters :=
  [⟨0,0,1,1,1,1,1,1,2,2⟩,
   ⟨0,0,1,2,1,2,2,4,4,5⟩,
   ⟨0,0,2,0,1,2,1,0,1,4⟩,
   ⟨0,0,2,4,1,0,26,8,2,2⟩,
   ⟨0,1,2,2,3,4,5,4,8,10⟩,
   ⟨0,1,3,1,2,4,2,1,4,8⟩,
   ⟨0,2,3,4,4,4,7,7,8,8⟩,
   ⟨0,2,4,2,3,6,0,4,6,12⟩,
   ⟨1,0,0,0,1,1,1,0,1,1⟩,
   ⟨1,0,0,0,1,1,1,1,2,3⟩,
   ⟨1,0,0,0,1,1,2,2,4,6⟩,
   ⟨1,0,0,0,1,1,2,4,6,10⟩,
   ⟨1,0,0,0,1,1,2,8,10,18⟩,
   ⟨1,0,0,0,1,1,3,1,4,5⟩,
   ⟨1,0,0,0,1,1,4,4,8,12⟩,
   ⟨1,0,0,0,1,1,4,6,10,16⟩,
   ⟨1,0,0,0,1,1,8,2,10,12⟩,
   ⟨1,0,1,2,1,1,2,2,2,1⟩,
   ⟨1,0,5,7,2,4,0,9,4,8⟩,
   ⟨1,1,1,2,3,4,3,8,8,13⟩,
   ⟨1,1,2,1,3,2,1,4,2,6⟩,
   ⟨1,1,2,2,2,2,2,2,3,3⟩,
   ⟨1,1,2,5,3,4,9,10,8,8⟩,
   ⟨1,2,3,4,5,5,8,8,10,11⟩,
   ⟨1,2,5,2,4,8,3,3,8,16⟩,
   ⟨2,0,1,2,1,5,3,0,5,16⟩,
   ⟨2,0,8,8,5,2,3,9,5,11⟩,
   ⟨2,1,2,4,4,4,8,8,9,9⟩,
   ⟨2,2,2,2,3,4,2,4,4,6⟩,
   ⟨2,2,3,3,3,3,3,3,4,4⟩,
   ⟨3,1,2,1,3,6,3,2,6,12⟩,
   ⟨3,2,4,5,3,4,1,5,4,5⟩,
   ⟨3,3,4,4,4,4,4,4,5,5⟩,
   ⟨4,4,4,5,4,5,3,6,4,5⟩,
   ⟨4,4,4,5,4,5,4,5,5,4⟩,
   ⟨4,4,5,5,5,5,5,5,6,6⟩,
   ⟨5,2,5,10,3,5,6,10,4,5⟩,
   ⟨5,5,6,6,6,6,6,6,7,7⟩,
   ⟨6,2,3,4,5,6,4,4,6,7⟩,
   ⟨6,5,5,5,6,6,6,5,6,6⟩,
   ⟨7,4,5,6,6,6,5,5,6,6⟩]

def finalOrdinary : Parameters := ⟨2,2,2,2,3,4,2,4,4,6⟩

def normalizedSignedDomains (n : Parameters) : Domains :=
  let D := signedDomains n
  {D with
    a := D.a.filter (fun z => decide (0 ≤ z))
    b := D.b.filter (fun z => decide (0 ≤ z))
    c := D.c.filter (fun z => decide (0 ≤ z))}

def strictSignedTables (n : Parameters) : List Parameters :=
  (search (normalizedSignedDomains n)).filter (fun p => decide (p.absolute ≠ n))

def signedPolynomials (n : Parameters) : List Coefficients :=
  ((strictSignedTables n).map (fun p => coefficients p.casimir)).eraseDups

def survivingPairs (inputs : List Parameters) : List (Parameters × Coefficients) :=
  inputs.flatMap fun n =>
    let ordinary := coefficients n.casimir
    ((signedPolynomials n).filter (jointNormTest ordinary)).map (fun q => (n,q))

def firstSigned : Coefficients := ⟨-96,1728,-9216,9216⟩
def secondSigned : Coefficients := ⟨-96,1920,-9216,9216⟩

theorem finalOrdinary_coefficients :
    coefficients finalOrdinary.casimir = ⟨-288,2880,-9216,9216⟩ := by decide +kernel

/-- The strict signed census, in the three nonnegative sign choices of §12. -/
theorem strictSigned_count :
    (ordinaryFieldCandidates.map fun n => (strictSignedTables n).length).sum = 1798 := by
  native_decide

/-- Polynomials are deduplicated separately for each ordinary tensor. -/
theorem signedPolynomials_count :
    (ordinaryFieldCandidates.map fun n => (signedPolynomials n).length).sum = 623 := by
  native_decide

theorem norm_survivors :
    survivingPairs ordinaryFieldCandidates = [(finalOrdinary,firstSigned),(finalOrdinary,secondSigned)] ∨
    survivingPairs ordinaryFieldCandidates = [(finalOrdinary,secondSigned),(finalOrdinary,firstSigned)] := by
  native_decide

end Papers.Rank4
