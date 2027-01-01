/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 09:33:46 +08:00
-/
import CatLib.FusionCategory.Frobenius.TestLines.PoleShape
import Lean.Util.CollectAxioms

open CatLib.Frobenius.External.Companion.Specialization
open Arrangement Arrangement.Diagonal Arrangement.Diagonal.Line

open Lean in
run_cmd do
  for name in [``reads_sum, ``pair_cluster, ``double_point,
      ``mapped_open, ``finite_shape, ``pole_shape,
      ``lift_reduction] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
