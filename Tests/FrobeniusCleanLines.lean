/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 09:31:53 +08:00
-/
import CatLib.FusionCategory.Frobenius.TestLines.CleanPoints
import Lean.Util.CollectAxioms

open CatLib.Frobenius.External.Companion.Specialization
open Arrangement Arrangement.Diagonal Arrangement.Diagonal.Line

open Lean in
run_cmd do
  for name in [``avoid, ``avoiding, ``separate,
      ``Diagonal.Line.slope, ``clean, ``clean_interpolate,
      ``clean_points] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
