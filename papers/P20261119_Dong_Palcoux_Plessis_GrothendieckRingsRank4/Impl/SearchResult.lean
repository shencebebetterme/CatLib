/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.Classification.RankFour.Census.Gram
public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.SearchCorrectness
public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.NormTest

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

/-- Boolean field comparison for the inner deduplication loop. It avoids
reducing equality proofs for the entire structure at every comparison. -/
private def sameCoefficients (r s : Coefficients) : Bool :=
  r.cubic == s.cubic && r.quadratic == s.quadratic && r.linear == s.linear && r.constant == s.constant

private theorem sameCoefficients_eq : sameCoefficients = (fun a b : Coefficients => a == b) := by
  funext a b
  apply Bool.eq_iff_iff.mpr
  cases a
  cases b
  simp [sameCoefficients,and_assoc]

private abbrev Report := ℕ × ℕ × List (Parameters × Coefficients)

/-- Compute all three results together, using the explicit Gram entries. -/
private def report (n : Parameters) : Report :=
  let tables := strictSignedTables n
  let polys := (tables.map (fun p => coefficients (Census.gramEntries p))).eraseDupsBy sameCoefficients
  let hits := polys.filter (jointNormTest (coefficients (Census.gramEntries n)))
  (tables.length,polys.length,hits.map fun q => (n,q))

private theorem report_eq (n : Parameters) :
    report n = ((strictSignedTables n).length,(signedPolynomials n).length,survivingPairs [n]) := by
  simp [sameCoefficients_eq,List.eraseDups,report,signedPolynomials,survivingPairs,Census.gramEntries_eq]

/-- Kernel-checked row totals in the order of the ordinary field test.
Each row is checked separately to bound the size of the reduction cache. -/
private def reports : List Report :=
  [(4,1,[]),(6,2,[]),(4,1,[]),(20,3,[]),
   (18,6,[]),(6,3,[]),(37,13,[]),(18,4,[]),
   (0,0,[]),(4,1,[]),(14,4,[]),(26,7,[]),
   (50,13,[]),(12,3,[]),(46,12,[]),(66,17,[]),
   (50,13,[]),(2,1,[]),(2,2,[]),(11,8,[]),
   (6,3,[]),(10,5,[]),(23,15,[]),(36,24,[]),
   (29,16,[]),(22,9,[]),(122,18,[]),(59,33,[]),
   (77,13,[(finalOrdinary,firstSigned),(finalOrdinary,secondSigned)]),(27,12,[]),(21,8,[]),(29,9,[]),
   (38,19,[]),(128,22,[]),(173,24,[]),(91,36,[]),
   (88,37,[]),(115,56,[]),(86,48,[]),(117,52,[]),
   (105,50,[])]

set_option maxHeartbeats 70000000 in
set_option maxRecDepth 60000 in
private theorem verified_reports : ordinaryFieldCandidates.map report = reports := by
  simp only [ordinaryFieldCandidates,reports,List.map_cons,List.map_nil,List.cons.injEq,and_true]
  repeat' apply And.intro
  all_goals as_aux_lemma => decide +kernel

/-- The strict signed census, in the three nonnegative sign choices of §12. -/
theorem strictSigned_count :
    (ordinaryFieldCandidates.map fun n => (strictSignedTables n).length).sum = 1798 := by
  calc
    _ = ((ordinaryFieldCandidates.map report).map Prod.fst).sum := by rw [List.map_map]; rfl
    _ = 1798 := by rw [verified_reports]; decide +kernel

/-- Polynomials are deduplicated separately for each ordinary tensor. -/
theorem signedPolynomials_count :
    (ordinaryFieldCandidates.map fun n => (signedPolynomials n).length).sum = 623 := by
  calc
    _ = ((ordinaryFieldCandidates.map report).map (fun r => r.2.1)).sum := by
      simp only [List.map_map,Function.comp_def,report_eq]
    _ = 623 := by rw [verified_reports]; decide +kernel

theorem norm_survivors :
    survivingPairs ordinaryFieldCandidates = [(finalOrdinary,firstSigned),(finalOrdinary,secondSigned)] ∨
    survivingPairs ordinaryFieldCandidates = [(finalOrdinary,secondSigned),(finalOrdinary,firstSigned)] := by
  left
  calc
    _ = (ordinaryFieldCandidates.map report).flatMap (fun r => r.2.2) := by
      simp [survivingPairs,List.flatMap_map,report_eq]
    _ = _ := by rw [verified_reports]; decide +kernel

end Papers.Rank4
