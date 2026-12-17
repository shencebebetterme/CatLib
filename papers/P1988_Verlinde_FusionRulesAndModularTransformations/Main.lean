/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.Modular.VerlindeOver

/-! # Fusion rules and modular transformations in 2D conformal field theory

Erik Verlinde (1988). [Source](https://doi.org/10.1016/0550-3213(88)90603-7)

Diagonalize fusion matrices and recover multiplicities from the categorical S-matrix.

[Paper 01 · scope and proofs](../../docs/papers/Modular.md#p01)
-/

open CatLib CatLib.FusionCenter

-- Conjugation by the Hopf matrix diagonalizes every fusion operator.
-- Inverting gives the actual multiplicities of triples of simple objects.
#check fusionMatrix_conjugation_over
#check categorical_verlinde_over
