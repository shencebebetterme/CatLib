/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 06:51:57 +08:00
-/
import CatLib.FusionCategory.Frobenius.QuasiRigid.InertiaTransfer
import Lean.Util.CollectAxioms

open CatLib.Frobenius.External.Companion

open Lean in
run_cmd do
  for name in [``permutationTwist.cont, ``permutationTwist.pure, ``permutationTwist.compare,
      ``permutationTwist.rank_eq, ``permutationTwist.kernel_rank, ``permutationTwist.transfer,
      ``Inertia.UnipotentOn.eigenvector, ``Inertia.transfer, ``Inertia.Relations.monodromy,
      ``Inertia.Relations.transport, ``Inertia.Relations.transport_primary] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
