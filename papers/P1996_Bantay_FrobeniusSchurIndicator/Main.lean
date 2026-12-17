/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.FrobeniusSchur
public import CatLib.FusionCategory.Indicators.ModularFormula

/-! # The Frobenius–Schur indicator in Conformal Field Theory

Peter Bantay (1996). [Source](https://arxiv.org/abs/hep-th/9610192v2)

Express the second indicator of a simple object in terms of fusion coefficients and twists.

[Paper 07 · scope and proofs](../../docs/papers/Modular.md#p07)
-/

open CatLib CatLib.FusionCenter

-- Equation (5) at the vacuum gives `ν₂` as a sum over pairs. Its
-- values on simples distinguish non-self-dual objects and both signs.
#check modular_secondIndicator
#check secondIndicator_of_not_selfDual
#check secondIndicator_selfDual
