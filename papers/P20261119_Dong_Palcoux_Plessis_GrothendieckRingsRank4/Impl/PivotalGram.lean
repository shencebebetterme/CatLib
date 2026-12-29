/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.Classification.RankFour.Census.Gram
public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.OrdinarySearch

/-! # Explicit symmetric Gram entries for the rank-four Casimir -/

@[expose] public section
namespace Papers.Rank4
open CatLib.RankFour

export CatLib.RankFour.Census (gramEntries gramEntries_eq)

def belowCutoffEntries (p : Parameters) (limit : ℤ) : Bool :=
  let B := gramEntries p
  let A : Matrix (Fin 4) (Fin 4) ℤ := fun i j => (if i = j then limit else 0) - B i j
  decide (0 < A 0 0 ∧ 0 < minor2 A 0 1 0 1 ∧
    0 < minor3 A 0 1 2 0 1 2 ∧ 0 < det4 A)

theorem belowCutoffEntries_eq (p : Parameters) (limit : ℤ) :
    belowCutoffEntries p limit = belowCutoff p limit := by
  simp only [belowCutoffEntries,belowCutoff,gramEntries_eq]

end Papers.Rank4
