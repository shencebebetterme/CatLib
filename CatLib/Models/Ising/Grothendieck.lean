/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import CatLib.FusionCategory.FusionChannels.RecouplingTable
public import CatLib.FusionRing.RankThree.Tables
public import CatLib.Models.Ising.Category

/-! # The Ising realization in rank three

The Ising category already constructed in the tensor categories book has
Table 1's K(1,0,0,0) as its actual Grothendieck table.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CatLib

namespace CatLib.RankThree

/-- The paper orders the spin line before the fermion, reversing the
book's order for the two nontrivial simples. -/
def isingNumbering : Fin 3 ≃ SimpleClass Ising.Category :=
  (Equiv.swap 1 2).trans (GradedVec.simpleClassEquiv ℂ)

/-- Multiplicities in the book's complex Ising fusion category realize
K(1,0,0,0) in the source's ordering. -/
theorem ising_categoryTable : categoryTable ℂ isingNumbering = selfDualTable 1 0 0 0 := by
  rw [isingNumbering, recoupling_categoryTable Ising.recoupling]
  exact funext₃ (by decide)

end CatLib.RankThree
