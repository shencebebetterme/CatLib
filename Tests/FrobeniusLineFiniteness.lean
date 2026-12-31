/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 05:26:17 +08:00
-/
import CatLib.FusionCategory.Frobenius.Deformation.TestingTower
import Lean.Util.CollectAxioms

open CatLib.Frobenius.Deformation

open Lean in
run_cmd do
  for name in [``finite_of_chart, ``induced_transport, ``fixed_of_comparison,
      ``extend_geometric, ``LineFiniteness.fixed, ``Curve.parameterize,
      ``Adic.restrictScalars, ``ThreePointFinite.line, ``line_iff,
      ``TestTower.uniform, ``TestTower.ordered, ``TestTower.all,
      ``ordered_of_three_point] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
