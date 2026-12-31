/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 01:19:34 +08:00
-/
import CatLib.FusionCategory.Frobenius.NumberFieldBoundary
import Lean.Util.CollectAxioms

/-! All full ordered faces and reduction of the entire test to number fields. -/

open CatLib.Frobenius.Growth CatLib.Frobenius.Growth.Association.Blocks

open Lean in
run_cmd do
  for name in [``cut_run, ``cut_roll, ``cut_swap,
      ``moving_mono, ``Division.size, ``Division.moving,
      ``Division.replace, ``Moves.inv, ``Moves.mul,
      ``Division.adjacent, ``lift, ``cut_reorder,
      ``Moves.on_interval, ``Moves.covers, ``Moves.face,
      ``Division.lift_face, ``moved_count, ``Association.Blocks.normalize,
      ``shifted_active, ``branch_map, ``lift_face,
      ``along, ``descend, ``FullTest.active,
      ``ordered_of_full, ``remaining_of_full, ``full_of_remaining,
      ``ordered_iff, ``remaining_iff, ``along_of_key,
      ``finite_faces, ``OnFaces.fan, ``specialized_faces,
      ``full_iff_numbers, ``ordered_numbers_iff, ``remaining_numbers_iff] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
