/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.FusionCategory.Deformation.FunctorInfinitesimal
public import CatLib.FusionCategory.Deformation.InfinitesimalAssociator

/-! # Twisting of monoidal structures

A. A. Davydov (1997). [Source](https://arxiv.org/abs/q-alg/9703001v1)

Identify first-order tensorator and associator deformations modulo gauge with H² and H³.

[Paper 38 · scope and proofs](../../docs/papers/Fusion.md#p38)
-/

open CatLib CatLib.DavydovYetter

-- Proposition 4, degrees two and three. The quotient allows precisely
-- gauges reducing to the identity over the dual numbers.
#check TensorDeformation.classEquiv
#check AssociatorDeformation.classEquiv
