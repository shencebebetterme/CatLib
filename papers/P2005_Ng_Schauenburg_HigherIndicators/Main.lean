/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.HigherRotationIndicator
public import CatLib.FusionCategory.Indicators.RotationTransport
public import CatLib.FusionCategory.Indicators.WindingArithmetic

/-! # Higher Frobenius–Schur Indicators for Pivotal Categories

Siu-Hung Ng and Peter Schauenburg (2005). [Source](https://arxiv.org/abs/math/0503167v2)

Prove periodicity of pivotal rotation and integrality properties of its traces.

[Paper 08 · scope and proofs](../../docs/papers/Modular.md#p08)
-/

open CatLib

-- Theorem 5.1. Rotation satisfies `R^(n+1) = 1`. All winding traces are
-- cyclotomic integers, with complementary windings related by conjugation.
#check cyclicRotationTrace_iso
#check cyclicRotationLinear_pow
#check cyclicRotationTrace_pow_integral
#check cyclicRotationTrace_conj
