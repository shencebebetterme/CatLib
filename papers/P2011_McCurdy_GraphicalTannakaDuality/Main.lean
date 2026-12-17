/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.TensorCategory.Reconstruction.Weak.Antipode
public import CatLib.TensorCategory.Reconstruction.Weak.BalancedFrobenius
public import CatLib.TensorCategory.Reconstruction.Weak.Bialgebra
public import CatLib.TensorCategory.Reconstruction.Weak.Reconstruction

/-! # Graphical Methods for Tannaka Duality of Weak Bialgebras and Weak Hopf Algebras in Arbitrary Braided Monoidal Categories

Micah Blake McCurdy (2011). [Source](https://arxiv.org/abs/1110.5542)

Reconstruct a weak bialgebra from a separable Frobenius functor to vector spaces and a weak antipode from duality.

[Paper 74 · scope and proofs](../../docs/papers/Reconstruction.md#p74)
-/

open CategoryTheory CatLib

#check BimoduleTensor.isSeparableFrobenius
#check FiberEnd.Weak.isWeakBialgebra
#check FiberEnd.Weak.isWeakAntipode
#check BimoduleTensor.weakHopf_of_system
#check BimoduleTensor.reconstruction
