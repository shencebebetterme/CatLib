/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-31 23:59:36 +08:00
-/
import CatLib.FusionCategory.Frobenius.RigidCohomology
import Lean.Util.CollectAxioms

/-! Rigidity of the simple constituents suffices for the two cohomology tests. -/

open CatLib.Frobenius.Growth CatLib.Frobenius.Growth.Association

open Lean in
run_cmd do
  for name in [``completion_injective, ``completion_equiv, ``adjoint_iff,
      ``AdjointRigid.precomp, ``AdjointRigid.returns_trace, ``AdjointRigid.simple_return,
      ``CoversAt.multiple, ``CoversAfter.combine, ``returns_of_atoms,
      ``AdjointRigid.summands, ``covers_of_return, ``continuous_summand,
      ``RigidSummands.returns, ``common_bounded, ``simultaneous_returns,
      ``periodic_family, ``RigidSummands.periodic, ``RigidSummands.fan,
      ``rigid_pentagon, ``AdjointRigid.deforms_of_aperiodic] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
