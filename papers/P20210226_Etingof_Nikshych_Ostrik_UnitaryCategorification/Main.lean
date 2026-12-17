/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.FusionCategory.Obstruction.HigherSchur

/-! # On a necessary condition for unitary categorification of fusion rings

Pavel Etingof, Dmitri Nikshych and Victor Ostrik (2021). [Source](https://arxiv.org/abs/2102.13239v2)

Prove higher character inequalities for braided pseudo-unitary realizations.

[Paper 37 · scope and proofs](../../docs/papers/Fusion.md#p37)
-/

open CatLib

-- Theorem 4.1(ii) for braided pseudo-unitary realizations, all arities.
#check Categorification.normalized_character_moment_nonneg
