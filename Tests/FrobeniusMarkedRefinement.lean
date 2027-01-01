/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 08:55:01 +08:00
-/
import CatLib.FusionCategory.Frobenius.MarkedInertia.MarkedRefinement
import Lean.Util.CollectAxioms

open CatLib.Frobenius.External.Companion.Specialization
open Arrangement Arrangement.Diagonal

open Lean in
run_cmd do
  for name in [``record_conjugate, ``Labels.records_conjugacy, ``read_quotient,
      ``Records.bounds, ``Records.generator, ``turn_shrinks_to,
      ``turn_once, ``WittPlace.separated, ``Bounds.sum_conjugate,
      ``pole_shrinks_to, ``pole_once, ``basedMotion_image,
      ``Shape.crosses, ``Shape.turn, ``choose_turn,
      ``IntegralTurn.read, ``Records.marks, ``marked_record] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
