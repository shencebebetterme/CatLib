/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 04:06:36 +08:00
-/
import CatLib.FusionCategory.Frobenius.MixedSections
import Lean.Util.CollectAxioms

/-! Simultaneous interpolation across all lengths and ranks. -/

open CatLib.Frobenius.Growth

open Lean in
run_cmd do
  for name in [``Association.Move.turns, ``Association.Move.Turns.side, ``Association.Move.packet_edges,
      ``Association.Move.packet_corners, ``Association.Move.LocalSolution.pull, ``Association.Move.LocalSolution.iterate,
      ``Torus.Summand.compatible, ``Torus.solves_iff, ``Torus.solves_defects,
      ``Torus.generic_solves, ``Torus.Varies.sections, ``Torus.blocks_iff,
      ``Torus.solves_blocks, ``Torus.generic_shared, ``Torus.Table.solves,
      ``Torus.Table.specialize, ``Torus.compatible_corners, ``Torus.Single.conditions,
      ``Torus.Single.project, ``Torus.Single.correct, ``Torus.generic_edges,
      ``Torus.common_sample, ``Torus.Single.local_solution, ``Torus.pulled_solution,
      ``Torus.common_at_place, ``Torus.common_finite, ``Torus.Single.of_equations,
      ``Torus.chamber_family, ``Torus.uniform_family, ``Torus.uniform_at,
      ``Torus.uniform, ``Torus.AllSystems.system, ``Torus.AllSystems.summand,
      ``Torus.AllSystems.mixed, ``Torus.AllSystems.pentagon, ``Torus.mixed_sections] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
