/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 23:17:41 +08:00
-/
import CatLib.FusionCategory.Frobenius.FiniteTransport
import Lean.Util.CollectAxioms

/-! Five-point primitives for entire families, including finite monodromy. -/

open CatLib.Frobenius.Growth

open Lean in
run_cmd do
  for name in [``Association.Potential.joints, ``Association.Compatible.chamber, ``Association.simultaneous_choice,
      ``Association.Prepared.compatible, ``Association.solve_samples, ``Association.all_samples,
      ``Association.shared_chamber, ``Association.prepared_pentagon, ``Association.eventually_split,
      ``Association.finite_prepared, ``Association.finite_pentagon] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
