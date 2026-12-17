/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.FusionCategory.Center.LocalDescent

/-! # The monoidal center construction and bimodules

Peter Schauenburg (2001). [Source](https://doi.org/10.1016/S0022-4049%2800%2900040-2)

Recover the center of a module category from local modules over the positive central lift.

[Paper 18 · scope and proofs](../../docs/papers/Morita.md#p18)
-/

open CatLib

-- Corollary 4.5 for positive lifts. Descend the half-braiding of a local
-- `A⁺`-module over the balancing quotient to obtain `Z(C)⁰_{A⁺} ≃ᵇʳ Z(C_A)`.
#check CentralCondensation.centralAlgebra_connectedEtale
#check CentralCondensation.localCenterEquivalence
