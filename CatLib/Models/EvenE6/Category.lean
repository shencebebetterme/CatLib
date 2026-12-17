/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.Models.EvenE6.Recoupling
public import CatLib.FusionCategory.FusionMultiplicity.Duality
public import CatLib.FusionCategory.FusionMultiplicity.Numbering
public import CatLib.FusionRing.RankThree.Tables

/-! # The even E₆ fusion category

The complex recoupling matrices determine the associator. The vacuum entries
determine cups and caps for each of the three simple lines. Numbering the
noninvertible line before the nontrivial invertible line gives Ostrik's
table `K(1,0,2,0)`.
-/

@[expose] public section
noncomputable section
open CategoryTheory CatLib
namespace CatLib.EvenE6

/-- The additive category of finite-dimensional labeled spaces with its even E₆ associator. -/
abbrev Category := recoupling.Space

/-- All three homogeneous lines are self-dual. -/
instance : RigidCategory Category :=
  recoupling.rigid vacuum_unique vacuum_nonzero vacuum_inverse

/-- The source numbers its three labels as the unit, the noninvertible line, and the sign line. -/
def numbering : Fin 3 ≃ SimpleClass Category := recoupling.numbering (Equiv.swap 1 2)

/-- The actual complex fusion category has the multiplication of the even E₆ row. -/
theorem categoryTable_eq : categoryTable ℂ numbering = RankThree.selfDualTable 1 0 2 0 := by
  funext a b c
  rw [numbering, recoupling.categoryTable_numbering, slots_card]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

end CatLib.EvenE6
