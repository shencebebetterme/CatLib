/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.PivotalLinearSearch
public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.PivotalGram

/-! # The self-dual pivotal census after the rank-two subring test -/

@[expose] public section
namespace Papers.Rank4
open CatLib.RankFour

/-- Reuse the ordinary elimination with the additional rank-two subring test. -/
def pivotalRows (m : ℕ) (limit b c d e f : ℤ) : List Parameters :=
  boundedRows true m limit b c d e f

def pivotalSlice (m : ℕ) (limit b : ℤ) : List Parameters :=
  boundedSlice true m limit b

end Papers.Rank4
