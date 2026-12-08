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
