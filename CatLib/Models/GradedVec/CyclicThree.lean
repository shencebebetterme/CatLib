/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.Models.GradedVec.GroupTable
public import CatLib.Models.RankThree.Tables
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # The pointed rank-three category -/

@[expose] public section

namespace CatLib

theorem RankThree.pointed_realization :
    categoryTable ℂ ((cyclicLabels 3).trans (GradedVec.simpleClassEquiv ℂ)) =
      RankThree.pointedTable := by
  rw [gradedVec_categoryTable]
  rfl

end CatLib
