/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 05:13:10 +08:00
-/
import CatLib.FusionCategory.Frobenius.Deformation.UniversalSections
import Lean.Util.CollectAxioms

open CatLib.Frobenius.Deformation

open Lean in
run_cmd do
  for name in [``CatLib.Frobenius.Deformation.normalize, ``Failure.no_fixed, ``Failure.fixed_curve,
      ``Failure.obstruction, ``Enough.all, ``retract_single,
      ``fan_motion, ``chamber_motion, ``ArithmeticOrdered.fans,
      ``ArithmeticOrdered.single, ``ArithmeticOrdered.family_five, ``ArithmeticOrdered.pentagon,
      ``AllLengths.sections, ``AllLengths.forms, ``ArithmeticOrdered.joint,
      ``remaining_boundary, ``AllLengths.boundary] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
