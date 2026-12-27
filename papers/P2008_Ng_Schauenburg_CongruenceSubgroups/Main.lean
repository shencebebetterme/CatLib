/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.GeneralizedExponent
public import CatLib.FusionCategory.Center.CongruenceTheorem
public import CatLib.FusionCategory.Center.ProjectiveCongruence

/-! # Congruence Subgroups and Generalized Frobenius–Schur Indicators

Siu-Hung Ng and Peter Schauenburg (2008). [Source](https://arxiv.org/abs/0806.2493v3)

Compute the cyclotomic action on signed indicators and identify the exact congruence level of the linear center action and the projective modular action.

[Paper 10 · scope and proofs](../../docs/papers/Modular.md#p10)
-/

open CatLib CatLib.FusionCenter

-- Both indices may be negative or zero. The field is uniform in both objects.
#check signedIndicator_eq_sum
#check signedIndicator_conj
#check generalizedIndicators_at_exponent

-- Theorems 6.7–6.8. At twist level `N`, the principal subgroups in the
-- kernel are precisely `Γ(m)` with `N ∣ m`.
#check center_gamma_le_ker_iff
#check ribbon_projective_gamma_le_ker_iff
#check ribbon_projective_range_finite
