/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 00:06:03 +08:00
-/
import CatLib.FusionCategory.Frobenius.RigidBoundary
import Lean.Util.CollectAxioms

/-! Forgetting inactive cuts and detecting cohomology with rigid simple summands. -/

open CatLib.Frobenius.Growth CatLib.Frobenius.Growth.Association

open Lean in
run_cmd do
  for name in [``Delete.count_zero, ``Delete.count_all, ``Delete.outer,
      ``Delete.between_map, ``Delete.count, ``Delete.ordered_count,
      ``Delete.active_edge, ``Delete.active_onto, ``Delete.factor,
      ``detect_actual_image, ``detect_image, ``joint_of_active_fans,
      ``joint_of_fans, ``AdjointRigid.of_pull, ``AdjointRigid.change,
      ``simple_change, ``RigidSummands.of_embedding, ``simple_rigid_boundary,
      ``rigid_boundary, ``adjoint_of_failure] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
