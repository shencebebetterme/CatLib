/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 21:09:01 +08:00
-/
import CatLib.FusionCategory.Frobenius.CabledPentagon
import Lean.Util.CollectAxioms

/-! Axiom checks for the cable identity. -/

open CatLib.Frobenius.Growth

open Lean in
run_cmd do
  for name in [``Double.artin, ``Double.twist_more, ``PentagonWord.drop,
      ``Double.read_word, ``Double.five] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
