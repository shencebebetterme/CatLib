/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.Models.EvenSU2Five.Recoupling
public import CatLib.FusionCategory.FusionChannels.RecouplingTable
public import CatLib.FusionRing.RankThree.Tables

/-! # A complex fusion category with the even SU(2)₅ multiplication table -/

@[expose] public section
noncomputable section
namespace CatLib.EvenSU2Five

open CategoryTheory CatLib

/-- Finite-dimensional graded spaces with the integer-spin level-five associator. -/
abbrev Category := recoupling.Space

instance : RigidCategory Category := recoupling.rigid (by decide) symbol_vacuum_ne_zero

theorem fusionCategory : IsFusionCategory ℂ Category := inferInstance

/-- The three simple lines have precisely the products K(1,1,1,0). -/
theorem category_table :
    categoryTable (C := Category) ℂ (GradedVec.simpleClassEquiv ℂ) = RankThree.selfDualTable 1 1 1 0 := by
  have h := recoupling_categoryTable recoupling (Equiv.refl (Fin 3))
  refine (show categoryTable (C := Category) ℂ (GradedVec.simpleClassEquiv ℂ) = _ from h).trans ?_
  funext i j k
  fin_cases i <;> fin_cases j <;> fin_cases k <;> decide

end CatLib.EvenSU2Five
