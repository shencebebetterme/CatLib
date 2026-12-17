/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.Modular.ProjectiveActionOver

/-! # Invariants of 3-manifolds and projective representations of mapping class groups via quantum groups at roots of unity

Volodymyr Lyubashenko (1994). [Source](https://arxiv.org/abs/hep-th/9405167v2)

Obtain the projective SL(2,ℤ) action on the closed torus from the Hopf matrix and inverse twists.

[Paper 67 · scope and proofs](../../docs/papers/Topology.md#p67)
-/

open CatLib CatLib.FusionCenter

-- Sections 1.3 and 6.3, semisimple closed torus only.
-- The Hopf matrix and inverse twists give the projective action.
#check sMatrix_pow_four_over
#check sMatrix_mul_inverseTwist_cube_over
#check exists_ribbonProjectiveRepresentation_over
