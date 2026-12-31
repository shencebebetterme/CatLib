/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 02:33:14 +08:00
-/
import CatLib.FusionCategory.Frobenius.FieldLattices
import Lean.Util.CollectAxioms

/-! Corollary 4.5 in characteristic zero -/

open CatLib.Frobenius

open Lean in
run_cmd do
  for name in [``ColoredBraid.eventually_braided_coordinates, ``Fields.braid_entries, ``Fields.braid_trace,
      ``Fields.spectrum, ``Fields.all_spectra, ``Fields.mixed_spectra,
      ``Fields.Realizes, ``Fields.Realizes.splitting, ``Fields.HasLattice,
      ``Fields.Realizes.lattice, ``Fields.word_lattice, ``Fields.map_span,
      ``Fields.map_basis, ``Fields.BraidedModel, ``Fields.model_hom,
      ``Fields.model_of_extension, ``Fields.exists_braided_model, ``Fields.BraidedModel.word,
      ``Fields.BraidedModel.lift, ``Fields.UniformLattices, ``Fields.uniform_lattices] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"
