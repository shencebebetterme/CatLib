/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 10:05:58 +08:00
-/
import CatLib.FusionCategory.Frobenius.Deformation.ScalarColumns
import Lean.Util.CollectAxioms

open CatLib.Frobenius.Deformation

open Lean in
run_cmd do
  for name in [``RationalResidue.unique, ``RationalResidue.sum, ``RationalResidue.inv_nat,
      ``ColumnBound.combine, ``ColumnBound.reflect, ``span_count,
      ``ColumnBound.of_span, ``Probe.commutes_sum, ``Probe.detects_pair,
      ``scalar_nonzero, ``Probe.column_injective, ``Probe.eigenvalues] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
