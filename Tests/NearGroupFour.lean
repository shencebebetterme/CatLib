/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:51:02 +08:00
-/
import CatLib.Models.NearGroupFour.Realization

/-! # Both rank-five near-group realizations of multiplicity four -/

open CategoryTheory CatLib CatLib.NearGroupFour

noncomputable section

example : FusionTable.UnitaryRealization.{1,0} (RankFive.table_laws .nearGroupKlein) :=
  unitaryRealization .klein

example : FusionTable.UnitaryRealization.{1,0} (RankFive.table_laws .nearGroupC4) :=
  unitaryRealization .cyclic

example (s : Shape) : UnitaryFusionCategory (unitaryModel s).Category := inferInstance

example (s : Shape) :
    categoryTable ℂ (unitaryRealization s).identification.indices 4 4 4 = 4 := by
  rw [unitary_table]
  cases s <;> decide +kernel

example (s : Shape) : fusionGlobalFPDim (C := (unitaryRealization s).C) ℂ =
    16 + 8 * Real.sqrt 2 := global_fp (unitaryRealization s).toRealization

example (s : Shape) : fusionFPDim ℂ ((unitaryRealization s).identification.indices 4).rep =
    2 + 2 * Real.sqrt 2 := fp (unitaryRealization s).toRealization 4

example (P : FusionTable.Realization ℂ (RankFive.table_laws .nearGroupKlein))
    (Q : FusionTable.Realization ℂ (RankFive.table_laws .nearGroupC4)) :
    ¬ TensorCategory.IsTensorEquivalent ℂ P.C Q.C := by
  intro h
  cases shape_of_equivalent (s := .klein) (t := .cyclic) P Q h

#print axioms CatLib.NearGroupFour.pentagon
#print axioms CatLib.NearGroupFour.certificate
#print axioms CatLib.NearGroupFour.unitaryRealization
#print axioms CatLib.NearGroupFour.maximal_multiplicity
#print axioms CatLib.NearGroupFour.shape_of_equivalent
