/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 22:28:48 +08:00
-/
import CatLib.FusionCategory.Frobenius.ColoredFrames
import Lean.Util.CollectAxioms

/-! Tensor transport for all interval cuts in a colored disk. -/

open CatLib.Frobenius.Growth

open Lean in
run_cmd do
  for name in [``Cable.comb, ``Cable.Opened.next, ``Cable.Comb.opened,
      ``Cable.Comb.stable, ``Cable.Comb.framed, ``Cable.framed] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
