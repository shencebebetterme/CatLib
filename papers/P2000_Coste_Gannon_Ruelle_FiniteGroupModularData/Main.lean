/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.Models.GradedVec.Twist.DoubleCharacters
public import CatLib.Models.GradedVec.Twist.DoubleSMatrix
public import CatLib.Models.GradedVec.Twist.DoubleTMatrix
public import CatLib.Models.GradedVec.Twist.DoubleVerlinde

/-! # Finite Group Modular Data

Antoine Coste, Terry Gannon and Philippe Ruelle (2000). [Source](https://arxiv.org/abs/hep-th/0001158v2)

Compute the Hopf matrix, twists and fusion coefficients from commuting fluxes and projective characters.

[Paper 60 · scope and proofs](../../docs/papers/Symmetry.md#p60)
-/

open CatLib

-- Equations (5.23)–(5.24), in the positive Hopf link convention.
-- Induced characters compute the categorical matrices and fusion rules.
#check TwistedGradedVec.hopfLink_eq_sum
#check TwistedDouble.normalizedS_label
#check TwistedDouble.twistScalar_label
#check TwistedDouble.fusionMultiplicity_label
