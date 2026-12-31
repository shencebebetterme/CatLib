/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 23:53:20 +08:00
-/
import CatLib.FusionCategory.Frobenius.AperiodicTests
import Lean.Util.CollectAxioms

/-! The pentagon and boundary tests on a finite Frobenius orbit. -/

open CatLib.Frobenius.Growth CatLib.Frobenius.Growth.Association

open Lean in
run_cmd do
  for name in [``Orbit.shift_apply, ``Orbit.moves, ``Orbit.shift_unit,
      ``Orbit.semi, ``Orbit.cont, ``Orbit.bundle_cont,
      ``Orbit.bundle_avoids, ``Orbit.fan, ``Orbit.semi_component,
      ``Orbit.edges, ``Orbit.solves, ``Transportable.periodic,
      ``Testing.cycle, ``PeriodicComparison.fan, ``PeriodicComparison.five,
      ``return_multiple, ``PeriodicAt.bundle, ``PeriodicComparison.samples,
      ``pentagon_on, ``Testing.periodic_pentagon, ``PeriodicComparison.infinite,
      ``exceptional_fans_iff, ``aperiodic_pentagon_iff] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
