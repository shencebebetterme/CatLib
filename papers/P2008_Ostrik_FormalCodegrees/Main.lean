/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.IntrinsicCodegree
public import CatLib.FusionCategory.Sphericalization.IntrinsicDNumber

/-! # On formal codegrees of fusion categories

Victor Ostrik (2008). [Source](https://arxiv.org/abs/0810.3242v2)

Prove the d-number condition on formal codegrees of complex fusion categories.

[Paper 32 · scope and proofs](../../docs/papers/Fusion.md#p32)
-/

open CatLib

-- Theorem 1.2 for fusion categories over ℂ. The representation can have
-- any positive finite dimension. No spherical structure is supplied.
#check InducedUnit.representationCodegree_isDNumber
#check InducedUnit.representationCodegree_conditions
#check IntrinsicSphericalization.intrinsicDimension_isDNumber
