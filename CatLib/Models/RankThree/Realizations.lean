/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import CatLib.Models.RankThree.Tables
public import CatLib.FusionCategory.Grothendieck.TableRealization
public import CatLib.Models.GradedVec.CyclicThree
public import CatLib.Models.Ising.Grothendieck
public import CatLib.Models.RepS3.Category
public import CatLib.Models.EvenSU2Five.Category
public import CatLib.Models.EvenE6.Category
public import CatLib.Models.GradedVec.Fusion
public import CatLib.Models.Ising.Fusion
public import CatLib.Models.FiniteGroupRepresentations.Fusion
public import CatLib.Models.EvenSU2Five.Fusion
public import CatLib.Models.EvenE6.Fusion

/-! # The five rank-three Grothendieck rings and their complex realizations -/

@[expose] public section
noncomputable section
open CategoryTheory CatLib
open scoped FiniteGroupRepresentations
namespace CatLib.RankThree

local instance : Fintype RepS3.G := fintypePerm

/-- A complex fusion category realizing the selected rank-three based ring. -/
abbrev Realization (a : Model) := FusionTable.Realization.{1, 0, 0} ℂ (table_laws a)

/-- Build the realization by identifying the fusion rules on its three simple objects. -/
def Realization.ofTable {a : Model} (C : Type 1) [Category.{0} C] [FusionCategory ℂ C]
    (e : Fin 3 ≃ SimpleClass C) (ht : categoryTable ℂ e = table a) : Realization a :=
  FusionTable.Realization.ofTable ℂ (table_laws a) C e ht

/-- The existence direction of Theorem 1.1. Every listed row is the based
Grothendieck ring of an explicitly constructed complex fusion category. -/
def realization : (a : Model) → Realization a
  | .pointed => Realization.ofTable _ _ pointed_realization
  | .ising => Realization.ofTable _ _ ising_categoryTable
  | .repS3 => Realization.ofTable _ _ RepS3.category_table
  | .evenE6 => Realization.ofTable _ _ EvenE6.categoryTable_eq
  | .evenSU2Five => Realization.ofTable _ _ EvenSU2Five.category_table

end CatLib.RankThree
