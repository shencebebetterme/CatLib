/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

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

Identify the double slide with the framed pairing, detect transparent objects in finite abelian scalar centers and factor the pointed matrix.

[Paper 98 · scope and proofs](../../docs/papers/HigherCenters.md#p98)
-/

open CategoryTheory CatLib CatLib.TwoCategory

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
