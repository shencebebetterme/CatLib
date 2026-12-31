/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 00:55:02 +08:00
-/
import CatLib.FusionCategory.Frobenius.NumberFieldFans
import Lean.Util.CollectAxioms

/-! Axiom checks for the number field reduction of boundary detection. -/

open CatLib.Frobenius.AlgebraicPoints

open Lean in
run_cmd do
  for name in [``algebraic, ``eventually_ne, ``eval_sum,
      ``Tracks.sum, ``Tracks.same, ``Tracks.assemble,
      ``separation, ``Tracks.columns, ``Tracks.columns_iff,
      ``Operators.act, ``Operators.mul, ``Operators.trace,
      ``Operators.same, ``Vectors.same, ``entries_on,
      ``cocycle_on, ``action_eq, ``action_tracks,
      ``number_action, ``cocycle_eq, ``cocycle_tracks,
      ``number_cocycle, ``rows_iff, ``ss_iff,
      ``Operators.ss, ``action_ss, ``restriction_ss,
      ``exact_at, ``along, ``nonzero_class,
      ``full_iff, ``action_full, ``action_simple,
      ``specialized_fan, ``specialized_failure, ``number_fans_iff,
      ``remaining_of_numbers] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
