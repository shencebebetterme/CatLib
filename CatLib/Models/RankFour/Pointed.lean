/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:11 +08:00
-/
module

public import CatLib.Models.GradedVec.GroupTable
public import CatLib.Models.RankFour.Catalog
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Logic.Equiv.Fin.Basic

/-! # The two rank-four pointed categorifications over ℂ -/

@[expose] public section

open CatLib

namespace CatLib.RankFour

/-- In the cyclic model the second basis element is the unique nontrivial involution. -/
def cyclicDegrees : Fin 4 ≃ Multiplicative (Fin 4) := Equiv.swap 1 2

/-- Coordinates on the two factors of the Klein group. -/
def kleinDegrees : Fin 4 ≃ Multiplicative (Fin 2 × Fin 2) := (finProdFinEquiv (m := 2) (n := 2)).symm

theorem cyclicFour_realization :
    categoryTable ℂ (cyclicDegrees.trans (GradedVec.simpleClassEquiv ℂ)) =
      Model.cyclicFour.table := by
  rw [gradedVec_categoryTable]
  exact funext₃ (by decide)

theorem kleinFour_realization :
    categoryTable ℂ (kleinDegrees.trans (GradedVec.simpleClassEquiv ℂ)) =
      Model.kleinFour.table := by
  rw [gradedVec_categoryTable]
  exact funext₃ (by decide)

end CatLib.RankFour
