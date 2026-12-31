/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 04:25:10 +08:00
-/
import CatLib.FusionCategory.Frobenius.Deformation.FixedCurve
import Lean.Util.CollectAxioms

open CatLib.Frobenius.Deformation

open Lean in
run_cmd do
  for name in [``height_one, ``through, ``quotient_finite,
      ``padic, ``precomplete_pi, ``finite_of_finite_reduction,
      ``Curve.finite, ``torsion_free, ``bound,
      ``Curve.embedding, ``point_on, ``dense,
      ``cut, ``complete_quotient] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
