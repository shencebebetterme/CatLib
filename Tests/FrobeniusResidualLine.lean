/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 18:55:12 +08:00
-/
import CatLib.FusionCategory.Frobenius.CuspInertia
import Lean.Util.CollectAxioms

/-! Geometric specialization on the marked line, including in positive characteristic. -/

open CatLib.Frobenius.External.Companion.Specialization.Mixed.Line

open Lean in
run_cmd do
  for name in [``residue_algebraic, ``gauss_algebraic, ``cusp_residue,
      ``geometric_compact, ``invariant_power, ``cusp_conjugate,
      ``fiber, ``Fiber.descends, ``Fiber.lift,
      ``Model.comparison, ``Comparison.modulo, ``Comparison.off,
      ``rotate, ``prescribed_power, ``prescribed_inertia,
      ``lift_parameter, ``Slice.at_point, ``Comparison.inertia_mod,
      ``Comparison.inertia] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
