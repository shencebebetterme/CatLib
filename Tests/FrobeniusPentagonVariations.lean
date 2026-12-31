/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 02:15:53 +08:00
-/
import CatLib.FusionCategory.Frobenius.PentagonTraceCriterion
import Lean.Util.CollectAxioms

/-! Tests for the behavior of the pentagon equations under Frobenius. -/

open CatLib.Frobenius.Growth.Association

open Lean in
run_cmd do
  for name in [``Move.onto, ``Move.extend_loops, ``Move.Aligned.first,
      ``Move.axes, ``Move.aligned, ``Move.intertwines,
      ``Move.five_turns, ``Move.FiveTurns.side, ``Move.FiveTurns.opposite,
      ``Move.ss_conj, ``Move.ss_onto, ``Move.ss_at,
      ``Move.edges, ``Move.faithful, ``Move.continuation_on,
      ``Move.push_lift, ``Move.projection, ``Move.Projects.kills,
      ``Move.basic_of_system, ``Move.Basic.push, ``Move.onto_extend,
      ``Move.Basic.value, ``Move.Basic.normal, ``Move.move_fixed,
      ``Move.Frame.same, ``Move.Basic.starts, ``Move.Frame.normal,
      ``Move.Frame.fixed, ``Move.Frame.ss, ``Move.Frame.difference,
      ``Move.corners, ``Move.reflect, ``Move.of_samples,
      ``Move.periodic, ``Move.sample_of_place, ``Move.fault_of_failure,
      ``Move.iterate, ``Move.orbit, ``Move.preserve_le,
      ``Move.preserve_span, ``Move.character_repeat, ``Move.specialize_fault,
      ``Move.keep_type, ``Move.infinite, ``Move.infinite_edges,
      ``Move.infinite_samples, ``Move.finite_iff] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
