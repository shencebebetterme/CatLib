/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 00:24:35 +08:00
-/
import CatLib.FusionCategory.Frobenius.UniformChambers
import Lean.Util.CollectAxioms

/-! Check a single four-point section at all lengths and ranks. -/

open CatLib.Frobenius.Growth CatLib.Frobenius.Growth.Association

open Lean in
run_cmd do
  for name in [``Coherent.inside, ``Potential.interior, ``Compatible.every_chamber,
      ``CatLib.Frobenius.Hodge.Weighted.simultaneous_dependent, ``Coordinates.Test.pad, ``Coordinates.Test.of_rank,
      ``Coordinates.all_ranks, ``Coordinates.Uniform.choice, ``Orbit.project_view,
      ``Orbit.project_compatible, ``Testing.periodic_potential, ``PeriodicComparison.potential,
      ``Coordinates.common_equations, ``Coordinates.Consequences.member, ``Coordinates.Consequences.system,
      ``Chamber.range_iff, ``chambers_of_equations, ``UniformOrdered.at_length,
      ``Transportable.recurrent, ``RigidSummands.recurrent, ``RigidSummands.good,
      ``finite_good, ``one_place, ``UniformOrdered.at_place,
      ``UniformOrdered.family, ``UniformOrdered.recurrent, ``UniformOrdered.fixed_place,
      ``UniformOrdered.sections] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
