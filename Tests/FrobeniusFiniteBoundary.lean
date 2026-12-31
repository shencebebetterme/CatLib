/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 23:27:34 +08:00
-/
import CatLib.FusionCategory.Frobenius.FiniteBoundaryDetection
import Lean.Util.CollectAxioms

/-! Contraction of marked cuts and boundary injectivity for all finite images. -/

open CatLib.Frobenius.Growth

open Lean in
run_cmd do
  for name in [``Double.include_injective, ``Double.full_period, ``Double.full_complement,
      ``Double.slides, ``Double.normalizes, ``Double.turn_iff,
      ``Double.power_turn, ``Double.outside_turn, ``Double.relations_turn,
      ``Double.Matches.descend, ``Double.Placement.remove, ``Double.placement,
      ``Double.contract, ``Association.Potential.fan_constant, ``Association.Compatible.fan,
      ``Association.Prepared.fan, ``Association.finite_fan, ``Association.detect_image,
      ``Association.joint_of_fans, ``Association.same_image_irreducible, ``Association.simple_finite_boundary,
      ``Association.finite_subsystem, ``Association.finite_boundary, ``Association.ExceptionalFans.joint,
      ``Association.ordered_boundary_of_exceptional, ``Association.remaining_of_exceptional] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
