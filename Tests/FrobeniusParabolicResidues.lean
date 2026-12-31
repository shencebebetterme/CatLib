/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 07:26:11 +08:00
-/
import CatLib.FusionCategory.Frobenius.QuasiRigid.ParabolicCover
import CatLib.FusionCategory.Frobenius.QuasiRigid.MarkedQuotient
import CatLib.FusionCategory.Frobenius.QuasiRigid.TameCurves
import Lean.Util.CollectAxioms

open CatLib.Frobenius.External.Companion

open Lean in
run_cmd do
  for name in [``Primary.root, ``Primary.lift_in, ``Primary.bound,
      ``Affine.NormalExtension.CurveOrders.tame_at, ``adicCocycles.ExactAt.generated, ``adicCocycles.mk_local,
      ``FreeAt.small_character, ``FreeAt.local_defect, ``FreeAt.marked_span,
      ``InvariantForm.local_unit, ``InvariantForm.local_zero, ``NormalInclusion.stable_local,
      ``NormalInclusion.reciprocal_local, ``MarkedResidues.span, ``NormalInclusion.marked_lower,
      ``KernelInclusion.marked_lower, ``ResidueQuotient.generated, ``ResidueQuotient.pull_marks] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
