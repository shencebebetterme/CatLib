/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 21:40:19 +08:00
-/
import CatLib.FusionCategory.Frobenius.OrderedSplitting
import Lean.Util.CollectAxioms

/-! From interval transport to semisimplicity for the whole ordered group. -/

open CatLib.Frobenius.Growth CatLib.Frobenius.Growth.Association

open Lean in
run_cmd do
  for name in [``Framed.transport, ``framed_of_transport, ``Controls.adjacent,
      ``Controls.interval, ``Controls.normal, ``induced,
      ``Testing.pure_splitting, ``Testing.framed_splitting] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
