/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 05:05:33 +08:00
-/
import CatLib.FusionCategory.Frobenius.Deformation.PrimaryExclusion
import Lean.Util.CollectAxioms

open CatLib.Frobenius.Deformation

open Lean in
run_cmd do
  for name in [``Based.eq_of_trace, ``Based.entries_mem, ``Based.finite_entries,
      ``Failure.non_torsion, ``Failure.infinite, ``extend_adic,
      ``Adic.place, ``Adic.spans, ``Adic.infinite,
      ``Adic.primary, ``Adic.avoids] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
