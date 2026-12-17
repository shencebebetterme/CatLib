/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.Models.GradedVec.GroupTable
public import CatLib.Models.RankFive.Tables
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # The cyclic pointed model at rank five -/

@[expose] public section

namespace CatLib

theorem RankFive.cyclic_realization :
    categoryTable ℂ ((cyclicLabels 5).trans (GradedVec.simpleClassEquiv ℂ)) =
      RankFive.table .vecC5 := by
  rw [gradedVec_categoryTable]
  exact funext₃ (by decide)

end CatLib
