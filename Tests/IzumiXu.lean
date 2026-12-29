/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:08:13 +08:00
-/
import CatLib.Models.IzumiXu.Catalog

/-! # Both C₃ near-group categories and their unitary models -/

open CatLib CatLib.IzumiXu

example : RankFour.Model.nearGroupC3Three.Represents (unitaryModel .three).Category :=
  unitary_represents .three

example : RankFour.Model.nearGroupC3Six.Represents (unitaryModel .six).Category :=
  unitary_represents .six

example : categoryTable ℂ (labels .six) 3 3 3 = 6 := table .six 3 3 3

example : fusionFPDim ℂ (labels .six 3).rep = 3 + 2 * Real.sqrt 3 := by
  rw [fp]
  norm_num [dimension,t,Branch.mult]
  ring

example : fusionGlobalFPDim (C := IzumiXu.Category .six) ℂ = 24 + 12 * Real.sqrt 3 :=
  extremal

#print axioms CatLib.IzumiXu.rows
#print axioms CatLib.IzumiXu.columns
#print axioms CatLib.IzumiXu.pentagon
#print axioms CatLib.IzumiXu.realization
#print axioms CatLib.IzumiXu.unitary_represents
#print axioms CatLib.IzumiXu.extremal
