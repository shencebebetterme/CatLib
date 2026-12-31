/-
Copyright (c) 2027 shence.
Authors: shence
Created: 2027-01-01 02:34:12 +08:00
-/
import integrations.gln.Consequences
import CatLib.FusionCategory.Frobenius.FieldLattices
import Lean.Util.CollectAxioms

/-! # Splitting, braid spectra and Corollary 4.5 in characteristic zero

All input and output objects can be reducible. For colored words one
can use the entire stabilizer or a finite index subgroup of the braid
group contained in the stabilizer.
-/

noncomputable section
namespace CatLib.Frobenius.Gln
open CategoryTheory Limits ArtinBraid ColoredBraid Representation
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096

universe u v

variable (k : Type*) [Field k] [CharZero k] [IsAlgClosed k]
    {C : Type*} [Category* C] [BraidedFusionCategory k C]

theorem braid_splitting_charZero (X S : C) (n : ℕ) :
    IsSemisimpleRepresentation (braidMultiplicityAction k X S n) :=
  Fields.braids k Gln.pure_braids X S n

theorem finite_index_braids_charZero (X S : C) (n : ℕ)
    (H : Subgroup (GroupOn n)) [H.FiniteIndex] :
    IsSemisimpleRepresentation ((braidMultiplicityAction k X S n).comp H.subtype) :=
  Fields.finite_index_braids k Gln.pure_braids X S n H

theorem braid_spectrum_charZero (X S : C) {n : ℕ} (g : GroupOn n) (z : k)
    (hz : (braidMultiplicityAction k X S n g).HasEigenvalue z) : IsIntegral ℤ z :=
  Fields.all_spectra Gln.proposition41 X S g z hz

variable {I : Type*} {n : ℕ} (w : Fin n → I) (A : I → C) [HasBiproduct A] (S : C)

theorem colored_braids_charZero :
    IsSemisimpleRepresentation (multiplicityAction w k A S) :=
  Fields.mixed_braids k w A S Gln.pure_braids

theorem colored_subgroup_charZero (H : Subgroup (GroupOn n)) [H.FiniteIndex]
    (keep : H ≤ stabilizer w) :
    IsSemisimpleRepresentation ((multiplicityAction w k A S).comp (Subgroup.inclusion keep)) :=
  Fields.mixed_subgroup k w A S Gln.pure_braids H keep

theorem colored_spectrum_charZero (g : stabilizer w) (z : k)
    (hz : (multiplicityAction w k A S g).HasEigenvalue z) : IsIntegral ℤ z :=
  Fields.mixed_spectra Gln.proposition41 w A S g z hz

theorem colored_lattice_charZero {R V : Type*} [Field R] [NumberField R] [Algebra R k]
    [AddCommGroup V] [Module R V] [FiniteDimensional R V]
    (ρ : Representation R (stabilizer w) V)
    (h : Fields.Realizes ρ (multiplicityAction w k A S)) : Fields.HasLattice ρ :=
  Fields.word_lattice Gln.proposition41 Gln.pure_braids w A S ρ h

theorem corollary45_charZero (C : Type*) [Category* C] [BraidedFusionCategory k C] :
    Fields.UniformLattices.{u,v} k C :=
  Fields.uniform_lattices k C Gln.proposition41 Gln.pure_braids

open Lean in
run_cmd do
  for name in [``Gln.braid_splitting_charZero, ``Gln.finite_index_braids_charZero, ``Gln.colored_braids_charZero,
      ``Gln.colored_subgroup_charZero, ``Gln.braid_spectrum_charZero, ``Gln.colored_spectrum_charZero,
      ``Gln.colored_lattice_charZero, ``Gln.corollary45_charZero] do
    let axioms ← collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on {ax}"
    logInfo m!"{name} uses only {axioms}"

end CatLib.Frobenius.Gln
