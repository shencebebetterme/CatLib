/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:45:09 +08:00
-/
import CatLib.Models.RankFive.Lpr24.Unitary

/-! # Regression checks for the non-self-dual fusion category of dimension 24 -/

noncomputable section
open CatLib CatLib.RankFive.Lpr24 CategoryTheory

example : FusionTable.Realization.{1, 0} ℂ (RankFive.table_laws .lpr24) := realization

example : categoryTable ℂ labels = RankFive.table .lpr24 := table

example : fusionGlobalFPDim (C := CatLib.RankFive.Lpr24.Category) ℂ = 24 := globalFPDim

example : fusionFPDim ℂ (labels 3).rep = 3 ∧ fusionFPDim ℂ (labels 4).rep = 3 := by
  rw [fpDim, fpDim]
  norm_num [dimension]

example : fusionDualClass ℂ (labels 3) = labels 4 ∧ fusionDualClass ℂ (labels 4) = labels 3 :=
  ⟨(dual_label 3).symm, (dual_label 4).symm⟩

example : fusionDualClass ℂ (labels 3) ≠ labels 3 := nonselfdual

example : UnitaryFusionCategory unitaryModel.Category := inferInstance

example : categoryTable ℂ unitaryRealization.identification.indices = RankFive.table .lpr24 :=
  unitary_table

#print axioms CatLib.RankFive.Lpr24.pentagon
#print axioms CatLib.RankFive.Lpr24.realization
#print axioms CatLib.RankFive.Lpr24.globalFPDim
#print axioms CatLib.RankFive.Lpr24.unitaryRealization
#print axioms CatLib.RankFive.Lpr24.unitary_table
