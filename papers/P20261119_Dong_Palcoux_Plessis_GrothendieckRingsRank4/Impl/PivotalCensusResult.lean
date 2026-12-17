/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.PivotalSearch
public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.PivotalCensusArithmetic
public meta import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.PivotalSearch
public meta import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.PivotalCensusArithmetic

/-! # Exhaustion of the primitive spherical rank-four candidates

The positive pivotal search runs independently for each possible minimum mixed
coefficient. Each returned tuple must occur in the four candidate lists or fail
the ordinary formal-codegree divisibility test.
-/

@[expose] public section
namespace Papers.Rank4
open CatLib.RankFour

private def candidates : List Parameters :=
  primitiveModels ++ quadraticFamilyRows ++ sphericalArithmeticRows ++ localInductionRows

private def sliceCovered (b : ℤ) : Bool :=
  (pivotalSlice 59 3600 b).all fun p =>
    decide (p ∈ candidates) || !(censusCodegrees (coefficients (gramEntries p)))

private def censusCovered : Bool :=
  let jobs := (entryDomain 59).map fun b => Task.spawn fun _ => sliceCovered b
  jobs.all Task.get

private theorem censusCovered_true : censusCovered = true := by native_decide

/-- Every tuple in the bounded pivotal search which passes the ordinary
d-number test belongs to the four explicit candidate lists. -/
theorem mem_pivotalCandidates {b : ℤ} {p : Parameters} (hb : b ∈ entryDomain 59)
    (hp : p ∈ pivotalSlice 59 3600 b)
    (hsieve : ordinaryCodegreeSieve (coefficients p.casimir) = true) :
    p ∈ primitiveModels ++ quadraticFamilyRows ++ sphericalArithmeticRows ++ localInductionRows := by
  have checked := List.all_eq_true.mp censusCovered_true
    (Task.spawn fun _ => sliceCovered b) (List.mem_map.mpr ⟨b,hb,rfl⟩)
  change sliceCovered b = true at checked
  have pass := List.all_eq_true.mp checked p hp
  apply of_decide_eq_true (p := p ∈ candidates)
  simpa only [gramEntries_eq,censusCodegrees_eq,hsieve,Bool.not_true,Bool.or_false] using pass

end Papers.Rank4
