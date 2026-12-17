/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.FusionCategory.Rigidity.ConventionalComplex
public import CatLib.FusionCategory.Rigidity.Ocneanu
public import CatLib.TensorCategory.Center.RelativeRigidRight

/-! # Davydov–Yetter cohomology, comonads and Ocneanu rigidity

Azat M. Gainutdinov, Jonas Haferkamp and Christoph Schweigert (2019). [Source](https://arxiv.org/abs/1910.06094v2)

Prove positive-degree vanishing of Davydov–Yetter cohomology for functors between fusion categories in characteristic zero.

[Paper 34 · scope and proofs](../../docs/papers/Fusion.md#p34)
-/

open CatLib CatLib.DavydovYetter

-- Corollary 3.18. For n > 0 every closed cochain has a primitive.
#check RelativeCenter.rightRigidCategory
#check exists_primitive
#check Multilinear.ocneanu
