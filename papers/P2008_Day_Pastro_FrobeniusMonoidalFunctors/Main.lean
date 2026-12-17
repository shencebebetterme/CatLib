/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.FrobeniusPairing
public import CatLib.CategoryTheory.Monoidal.FrobeniusTransformations

/-! # Note on Frobenius monoidal functors

Brian Day and Craig Pastro (2008). [Source](https://arxiv.org/abs/0801.4107v2)

Frobenius monoidal functors preserve dual pairs. Transformations respecting both structures are invertible at dualizable objects.

[Paper 73 · scope and proofs](../../docs/papers/Reconstruction.md#p73)
-/

open CategoryTheory CatLib

#check mapFrobeniusPairing
#check mapFrobeniusPairing_of_separable
#check isIso_of_pairing_maps
#check isIso_app_of_pairing
#check isIso_of_monoidal_comonoidal
