/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:43:36 +08:00
-/
module

public import CatLib.Models.SlTwo.Catalog
public import CatLib.Models.SlTwo.UnitarySubcategory
public import CatLib.Models.RankFive.Verification

/-! # Unitary SU(2) realizations in the low-rank catalog -/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo
open FusionTable
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

def fibonacciUnitary : UnitaryRealization.{1,0} (RankTwo.table_laws 1) :=
  (SU2.unitaryEven 3).relabel _ (by rw [fibonacci_even_table])

def levelThreeUnitary : UnitaryRealization.{1,0} RankFour.Model.fibonacciTimesC2.table_laws :=
  UnitaryRealization.reindex (SU2.unitaryRealization 3) _ levelSixEvenLabels levelThree_table

def levelSixEvenUnitary : UnitaryRealization.{1,0} RankFour.Model.adjointSU2Level6.table_laws :=
  UnitaryRealization.reindex (SU2.unitaryEven 6) _ levelSixEvenLabels levelSixEven_table

def levelSevenEvenUnitary : UnitaryRealization.{1,0} RankFour.Model.adjointSU2Level7.table_laws :=
  UnitaryRealization.reindex (SU2.unitaryEven 7) _ levelSevenEvenLabels levelSevenEven_table

def levelFourUnitary : UnitaryRealization.{1,0} (RankFive.table_laws .su2Level4) :=
  (SU2.unitaryRealization 4).relabel _ (by rw [levelFour_table])

def levelEightEvenUnitary : UnitaryRealization.{1,0} (RankFive.table_laws .adjointSU2Level8) :=
  (SU2.unitaryEven 8).relabel _ (by rw [levelEightEven_table])

def levelNineEvenUnitary : UnitaryRealization.{1,0} (RankFive.table_laws .adjointSU2Level9) :=
  (SU2.unitaryEven 9).relabel _ (by rw [levelNineEven_table])

end CatLib.SlTwo
