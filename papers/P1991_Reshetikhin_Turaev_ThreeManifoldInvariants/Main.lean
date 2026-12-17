/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.Modular.AlgebraicGaussSums
public import CatLib.ModularFunctor.SurfaceInvariants
public import CatLib.ModularFunctor.TorusSurgery

/-! # Invariants of 3-manifolds via link polynomials and quantum groups

N. Reshetikhin and V. G. Turaev (1991). [Source](https://doi.org/10.1007/BF01239527)

Show that the surgery normalization cancels the factors for either sign of a framed unknot insertion.

[Paper 70 · scope and proofs](../../docs/papers/Topology.md#p70)
-/

open CatLib CatLib.FusionCenter CatLib.ModularFunctor

-- First Kirby move at the level of the surgery normalization.
#check positive_mul_negativeGaussSum
#check surgeryScalar_split
#check surgeryScalar_blowup
