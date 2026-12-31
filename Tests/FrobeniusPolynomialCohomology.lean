/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 04:49:27 +08:00
-/
import CatLib.FusionCategory.Frobenius.Deformation.PolynomialChambers
import Lean.Util.CollectAxioms

open CatLib.Frobenius.Deformation

open Lean in
run_cmd do
  for name in [``independent_minor, ``higher_rank_minor, ``rank_stable,
      ``Axes.inj, ``Family.rank, ``Family.nullity,
      ``extension, ``feasible_stable, ``Action.fan,
      ``Action.semisimple, ``Action.edges, ``Action.faces,
      ``single_iff, ``Action.chamber] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
