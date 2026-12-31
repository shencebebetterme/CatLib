/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 23:44:25 +08:00
-/
import CatLib.FusionCategory.Frobenius.TransportableSystems
import Lean.Util.CollectAxioms

/-! Local semisimplicity from a global comparison on the ordered group. -/

open CatLib.Frobenius.Growth CatLib.Frobenius.Growth.Association

open Lean in
run_cmd do
  for name in [``Spectrum.mem_above, ``Spectrum.included, ``Spectrum.threshold,
      ``Spectrum.above_cases, ``Spectrum.lower_product, ``Spectrum.lower_of_product,
      ``Spectrum.equal_filtrations, ``Spectrum.pure_conjugation, ``Spectrum.filtered_rotation,
      ``Bounds.rotated, ``Bounds.interval, ``Bounds.generators,
      ``Bounds.invariant, ``filtration_commutes, ``Bounds.normal,
      ``Coherent.reaches, ``Bounds.travel, ``Testing.pairs,
      ``Testing.splitting_iff, ``Transportable.prepared, ``prepared_iff,
      ``Transportable.fan, ``transportable_pentagon, ``Testing.fan,
      ``exceptional_iff] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
