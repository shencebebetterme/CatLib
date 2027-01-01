/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 09:04:26 +08:00
-/
import CatLib.FusionCategory.Frobenius.MarkedInertia.TameDeck
import CatLib.FusionCategory.Frobenius.MarkedInertia.CoveredDirections
import Lean.Util.CollectAxioms

open CatLib.Frobenius.External.Companion.Specialization
open Arrangement Arrangement.Diagonal

open Lean in
run_cmd do
  for name in [``Generator.push, ``Marks.push, ``RealizedAt.push,
      ``tameDeck_surj, ``tameDeck_project, ``closed_test,
      ``compact_conj, ``profinite_conj, ``covered_limit,
      ``Through.ordered_map, ``lower_point, ``RealizedAt.cyclic,
      ``MarkedLevels.cyclic, ``MarkedLevels.prescribed] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
