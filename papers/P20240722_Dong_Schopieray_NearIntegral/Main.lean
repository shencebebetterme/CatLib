/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 21:42:24 +08:00
-/
module

public import CatLib.FusionCategory.NearIntegral.Basic

/-! # Near-integral fusion

Jingcheng Dong and Andrew Schopieray,
[arXiv:2407.15955](https://arxiv.org/abs/2407.15955).
See the [guide](README.md) for scope.
-/

open CatLib

-- Section 3.1 and Lemma 3.2.
#check BasedRingData.IsNearIntegralAt.mul_exceptional
#check BasedRingData.IsNearIntegralAt.exceptional_mul
#check BasedRingData.IsNearIntegralAt.integral_left
#check BasedRingData.IsNearIntegralAt.integral_right
#check BasedRingData.IsNearIntegralAt.square_coeff
#check BasedRingData.IsNearIntegralAt.quadratic
#check BasedRingData.IsNearIntegralAt.kappa_lt_mass

-- Proposition 3.3 and Theorem 3.6.
#check BasedRingData.IsNearIntegralAt.negativeCharacter_negative
#check BasedRingData.IsNearIntegralAt.negativeCharacter_ne
#check BasedRingData.IsNearIntegralAt.character_ne_zero_iff
#check BasedRingData.isNearIntegralAt_iff
#check exists_nearIntegralAt_iff
#check isNearIntegralAt_iff_basedRing
#check isNearIntegralAt_iff_character

-- Fusion category consequences.
#check IsNearIntegralAt.fusion_natural
#check IsNearIntegralAt.no_other_constituent
#check IsNearIntegralAt.square_multiplicity
#check IsNearIntegralAt.quadratic
#check IsNearIntegralAt.generator
