/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 09:20:22 +08:00
-/
import CatLib.FusionCategory.Frobenius.MarkedInertia.CoveredPlace
import CatLib.FusionCategory.Frobenius.MarkedInertia.PrimitiveOn
import CatLib.FusionCategory.Frobenius.MarkedInertia.IntegralLines
import Lean.Util.CollectAxioms

open CatLib.Frobenius.External.Companion.Specialization
open Arrangement Arrangement.Diagonal

open Lean in
run_cmd do
  for name in [``Reads.div, ``Scaled.forms, ``Scaled.ratio,
      ``Scaled.cluster, ``Scaled.pole, ``on_chart,
      ``place_center, ``fixes_above, ``point_root,
      ``primitive_point, ``label_degree, ``forget_open,
      ``label_index, ``place_lift, ``place_degree,
      ``place_agrees, ``MarkedLevels.at_place, ``compact_model,
      ``inertia_character, ``primitive_on_of_moves, ``disk_regular,
      ``disk_difference, ``disk_scaled] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
