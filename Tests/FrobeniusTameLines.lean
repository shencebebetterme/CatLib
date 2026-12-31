/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 12:51:32 +08:00
-/
import CatLib.FusionCategory.Frobenius.SpecializedTests
import Lean.Util.CollectAxioms

/-! Regression tests for geometric lines and specialization of tame orders. -/

open CatLib.Frobenius.External.Companion.Specialization.Axis

open Lean in
run_cmd do
  for name in [``leading_power, ``finite_action, ``orbit_sum,
      ``IntegralOrders.tame_value, ``IntegralOrders.root_value, ``Line.inertia,
      ``avoid, ``Center.evaluate, ``Line.direction,
      ``contact, ``Line.test, ``finite_domain,
      ``realize, ``Realizes.regular, ``Generic.adjoin_mem,
      ``Generic.separable, ``Admissible.probes] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
