/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 00:42:21 +08:00
-/
import CatLib.FusionCategory.Frobenius.ExceptionalCharacters
import Lean.Util.CollectAxioms

/-! Axiom checks for trace finiteness and variation on failed boundary tests. -/

open CatLib.Frobenius.Growth CatLib.Frobenius.Growth.Association

open Lean in
run_cmd do
  for name in [``pull_primitive, ``profinite_primitive, ``Testing.pull_fan,
      ``Testing.reflects_fan, ``Testing.fan_iterate, ``finite_function_constant,
      ``finite_of_values, ``finite_sums, ``finite_traces,
      ``translate_apply, ``trace_return, ``trace_return_of_finite,
      ``simple_of_trace_return, ``FiniteSpectra.sub, ``Returns.characters,
      ``spectra_of_characters, ``Returns.spectra, ``FiniteSpectra.characters,
      ``FiniteSpectra.returns, ``returns_iff, ``close_splits,
      ``Testing.fixes_quotient, ``WeightedOrdered.close_action, ``Testing.meridian_conjugate,
      ``translate_span, ``translate_simple, ``varying_trace,
      ``fan_variations, ``infinite_fan_traces, ``fan_of_finite_traces] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
