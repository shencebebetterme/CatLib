/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 03:04:45 +08:00
-/
import CatLib.FusionCategory.Frobenius.PrincipalPhases
import Lean.Util.CollectAxioms

/-! Expanding modes and independent principal phases. -/

open CatLib.Frobenius.Growth.Torus

open Lean in
run_cmd do
  for name in [``Principal.step, ``Principal.converges, ``Principal.inj,
      ``Principal.cont, ``Principal.transfer, ``Near.pow_injective,
      ``Slope.geometric, ``Slope.of_log, ``wave_mem,
      ``wave_of_mem, ``wave_slope, ``modes_mul,
      ``leading, ``survives, ``eliminate,
      ``independence, ``Phase.determined, ``sample_independent] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
