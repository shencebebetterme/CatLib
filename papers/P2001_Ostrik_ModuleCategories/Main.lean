/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.FusionCategory.IndecomposablePresentation
public import CatLib.FusionCategory.SimpleModuleGenerator

/-! # Module categories, weak Hopf algebras and modular invariants

Viktor Ostrik (2001). [Source](https://arxiv.org/abs/math/0111139v1)

Realize indecomposable semisimple module categories by connected separable algebras in the fusion case.

[Paper 14 · scope and proofs](../../docs/papers/Morita.md#p14)
-/

open CatLib

-- Theorem 1. Internal Hom out of a simple gives the equivalence
-- `m ↦ [i,m]` to modules for the connected separable algebra `[i,i]`.
#check ModuleInternalHom.reconstructionFromSimple
#check ModuleInternalHom.indecomposable_iff_connected_presentation
