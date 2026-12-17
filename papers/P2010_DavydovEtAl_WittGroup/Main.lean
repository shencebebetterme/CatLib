/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.FusionCategory.Witt.Anisotropic
public import CatLib.FusionCategory.Witt.Cancellation
public import CatLib.FusionCategory.Witt.Condensation

/-! # The Witt group of non-degenerate braided fusion categories

Alexei Davydov, Michael Müger, Dmitri Nikshych and Victor Ostrik (2010). [Source](https://arxiv.org/pdf/1009.2117#page=23)

Prove existence and uniqueness of the completely anisotropic representative of a Witt class.

[Paper 20 · scope and proofs](../../docs/papers/Morita.md#p20)
-/

open CatLib

-- Theorem 5.13. A Witt class has a completely anisotropic representative,
-- unique up to linear braided equivalence.
#check Witt.condensation
#check Witt.exists_anisotropic_reduction
#check Witt.exists_unique_anisotropic
#check Witt.class_eq_iff_stablyEquivalent
