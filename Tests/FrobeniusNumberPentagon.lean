/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 01:01:21 +08:00
-/
import CatLib.FusionCategory.Frobenius.NumberFieldPentagon
import Lean.Util.CollectAxioms

/-! Axiom checks for simultaneous specialization of the pentagon equations. -/

open CatLib.Frobenius.AlgebraicPoints

open Lean in
run_cmd do
  for name in [``augmented_iff, ``Problem.residual, ``Problem.in_span,
      ``Problem.mem_space, ``number_sample_of, ``Problem.eventually_good,
      ``Problem.numbers, ``Problem.five, ``Problem.four,
      ``Problem.on_five, ``Problem.on_four, ``Problem.vector,
      ``Problem.coboundary, ``Problem.all_rows, ``Problem.row_vectors,
      ``Problem.scalar_rows, ``Problem.directions_fixed, ``Problem.on_columns,
      ``Problem.on_nodes, ``Problem.on_rhs, ``Problem.entries,
      ``Problem.targets, ``Problem.in_span_iff, ``edge_ss,
      ``edges_iff, ``samples_iff, ``number_pentagon_iff] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
