/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.FusionCategory.Center.CongruenceIntersection
public import CatLib.FusionCategory.Finiteness.ModularTwists

/-! # The kernel of the modular representation and the Galois action in RCFT

Peter Bantay (2001). [Source](https://arxiv.org/abs/math/0102149v2)

Compute the intersection of the kernel with Γ₁(N) at the twist level.

[Paper 11 · scope and proofs](../../docs/papers/Modular.md#p11)
-/

open CatLib CatLib.FusionCenter

-- Theorem 3, in the linear center action and the general projective action.
-- The kernel meets `Γ₁(N)` in exactly `Γ(N)`. The conductor is bounded by rank.
#check center_ker_inf_gammaOne
#check ribbon_projective_ker_inf_gammaOne
#check ribbonTwistLevel_dvd_rankBound
