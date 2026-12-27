/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module
public import CatLib.FusionCategory.Grading.RotationBound

public import CatLib.FusionCategory.Indicators.Exponent
public import CatLib.FusionCategory.Indicators.HigherIndicator
public import CatLib.FusionCategory.Indicators.ModularFormula

/-! # Frobenius–Schur Indicators and Exponents of Spherical Categories

Siu-Hung Ng and Peter Schauenburg (2006). [Source](https://arxiv.org/abs/math/0601012v3)

Relate indicators to induction into the center and characterize the exponent using all objects.

[Paper 09 · scope and proofs](../../docs/papers/Modular.md#p09)
-/

open CatLib CatLib.FusionCenter

-- Theorems 4.1 and 5.5. Central induction computes the rotation trace.
-- Testing `νₘ(X) = dim(X)` on every object recovers the exact central twist order.
#check CatLib.induction_twist_trace_rotation
#check higherGaussSum_center
#check regularIndicator_eq_dimension_iff
#check frobeniusSchurExponent_dvd_iff
-- Theorems 7.5 and 7.7. Paired labels give the modular sum and the
-- same test detects the twist order in the original modular category.
#check modular_rotationIndicator
#check ribbonTwistLevel_dvd_iff_rotation
#check ribbonTwistLevel_dvd_iff_simple_rotation
#check frobeniusSchurExponent_eq_orderOf_twists
#check rotationExponent_eq_orderOf_twists
