/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 08:45:31 +08:00
-/
import CatLib.FusionCategory.Frobenius.MarkedInertia.PrimitiveMonodromy
import Lean.Util.CollectAxioms

open CatLib.Frobenius.External.Companion.Specialization
open Arrangement Arrangement.Diagonal

open Lean in
run_cmd do
  for name in [``integral_range, ``Center.rational, ``Layer.transitive,
      ``rootChar_conj, ``Layer.phase_scale, ``Layer.inertia_injective,
      ``Layer.conjugate_at, ``Layer.image_generated, ``Shrinking.restriction_residual,
      ``Layer.Algebraized.limit_point, ``Specified.ratio, ``Specified.base_limits,
      ``witt_place, ``specializes_to, ``Layer.total_root,
      ``Layer.action_power, ``Endpoint.divides, ``primitive_endpoint,
      ``specializes_generator] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
