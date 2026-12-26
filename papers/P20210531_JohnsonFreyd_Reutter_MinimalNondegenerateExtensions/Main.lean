/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.FusionCategory.Fermionic.Torsor
public import CatLib.TwoCategory.Center.Characters
public import CatLib.TwoCategory.Center.Transparency
public import CatLib.TwoCategory.Gray.Braided.Fusion
public import CatLib.TwoCategory.Gray.Braided.LoopUnit
public import CatLib.TwoCategory.Pairing.Characters
public import CatLib.TwoCategory.Pairing.Coherence
public import CatLib.TwoCategory.Pairing.Factorization
public import CatLib.TwoCategory.Pairing.Fourier
public import CatLib.TwoCategory.Pairing.Reduction
public import CatLib.TwoCategory.Pairing.Trace

/-! # Minimal nondegenerate extensions

Theo Johnson-Freyd and David Reutter (2021). [Source](https://arxiv.org/abs/2105.15167)

Prove existence over ℂ, classify the marked extensions by their Witt classes and identify the sixteen-fold action. The higher center calculations identify the double slide with the framed pairing.

[Paper 98 · scope and proofs](../../docs/papers/HigherCenters.md#p98)
-/

open CategoryTheory CatLib CatLib.TwoCategory

#check SuperCenter.exists_minimalExtension
#check SuperWitt.Model.exists_minimalExtension
#check SuperWitt.Model.exists_lift
#check SuperWitt.baseChange_surjective
#check SuperWitt.exists_split_representative

#check Pairing.braiding
#check Pairing.normalized
#check Pairing.framedS_eq
#check Pairing.surface_transparent_iff
#check Pairing.particle_transparent_iff
#check Pairing.tripleCentralizer
#check Pairing.doubleCentralizer
#check Pairing.nondegenerate_iff
#check Pairing.reduced_nondegenerate
#check Pairing.characterEquiv
#check Pairing.framedS_factor
#check Pairing.row_orthogonality
#check Pairing.column_orthogonality
#check Pairing.inversion
#check Pairing.factorization_iff
#check Pairing.complement_nondegenerate
#check Pairing.matrix_kronecker
#check HigherCenter.transparent_label
#check HigherCenter.transparent_iff_equivalent_unit
#check HigherCenter.particleEquiv
#check HigherCenter.doubleSlide_eq_framedS
#check HigherCenter.complex_transparent_iff
#check Gray.Braiding.loop_symmetry_of_braiding
#check Gray.BraidedFusion.omega
#check Gray.BraidedFusion.omega_sMatrix_rank
#check Gray.BraidedFusion.omega_modular_iff_vec
#check Gray.BraidedFusion.canonical_modular_iff
#check Gray.IsFusion.no_braiding_of_nondegenerate_loops

-- Extensions marked by the base embedding.
#check CatLib.Fermionic.Extension.card
#check CatLib.Fermionic.Extension.over_iff
#check CatLib.Fermionic.Extension.over_iff_braided
#check CatLib.Fermionic.Extension.fiberEquiv
#check CatLib.Fermionic.Extension.witt_vadd
#check CatLib.Fermionic.Extension.witt_vsub
#check CatLib.Fermionic.Extension.enumerate
