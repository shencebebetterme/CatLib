/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 02:27:15 +08:00
-/
import CatLib.FusionCategory.Frobenius.ColoredBraidSplitting
import Lean.Util.CollectAxioms

/-! Braid representations over characteristic-zero fields -/

open CatLib.Frobenius

open Lean in
run_cmd do
  for name in [``Fields.matrix_test, ``Fields.matrix_base_change, ``Fields.simple_iff,
      ``Fields.map_inclusions, ``Fields.extend_columns, ``Fields.actionOn,
      ``Fields.powerComparison, ``Fields.braid_naturality, ``Fields.splitting_iff,
      ``Fields.finite_index, ``Fields.simple_braids, ``Fields.finite_index_braids,
      ``Fields.braids, ``Fields.mixed_subgroup, ``Fields.mixed_braids] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
