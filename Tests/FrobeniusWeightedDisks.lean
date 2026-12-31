/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 22:34:46 +08:00
-/
import CatLib.FusionCategory.Frobenius.WeightedDiskGeometry
import Lean.Util.CollectAxioms

/-! From arithmetic actions to divisibility, including both cohomology steps. -/

open CatLib.Frobenius.Growth

open Lean in
run_cmd do
  for name in [``Cable.exterior, ``Cable.clean_pair, ``Cable.pairs,
      ``Association.Framed.dual, ``Association.Pairs.dual, ``Cable.prepared,
      ``Association.equipped, ``Association.detection, ``Association.five,
      ``disk_rigidity, ``CatLib.Frobenius.Growth.spectrum, ``divisibility] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
