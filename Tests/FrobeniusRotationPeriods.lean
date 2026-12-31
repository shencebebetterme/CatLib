/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 22:01:08 +08:00
-/
import CatLib.FusionCategory.Frobenius.RotationPeriods
import Lean.Util.CollectAxioms

/-! One four-point section computes every compatible adjacent rotation. -/

open CatLib.Frobenius.Growth

open Lean in
run_cmd do
  for name in [``Primitive.System.primitive, ``Primitive.System.span, ``Primitive.Turn.action,
      ``Primitive.Data.level, ``Primitive.Data.off, ``Primitive.choose,
      ``Primitive.Data.support_gap, ``Primitive.Data.period] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
