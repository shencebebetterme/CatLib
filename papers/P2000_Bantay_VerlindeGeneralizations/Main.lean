/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.ModularFunctor.HalfTwist

/-! # On generalizations of Verlinde's formula

Peter Bantay (2000). [Source](https://arxiv.org/abs/hep-th/0007164v1)

Compute the torus involution trace as a four-point twisted dimension and a sum of squared indicators.

[Paper 68 · scope and proofs](../../docs/papers/Topology.md#p68)
-/

open CatLib CatLib.FusionCenter CatLib.ModularFunctor

-- The indicator evaluation below (9) for the elliptic involution.
#check torus_involution_entry
#check torus_involution_trace

-- Equations (4)–(9) at characteristic 1/2. The choice of roots for
-- the vacuum column disappears from its square.
#check twistColumn_phase
#check indicator_twistColumn
#check sMatrix_bilinear_sum
#check halfLambdaVacuum
#check halfLambdaVacuum_sq
#check fourHalfTwistedDimension
#check torus_involution_twisted_dimension
#check exists_fourHalfTwistedDimension
