/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.FusionCategory.Center.DimensionSquare
public import CatLib.FusionCategory.Center.NonzeroDimension
public import CatLib.FusionCategory.Center.NegativeGaussSum
public import CatLib.FusionCategory.Center.SphericalModularity

/-! # From subfactors to categories and topology II. The quantum double of tensor categories and subfactors

Michael Müger (2001). [Source](https://arxiv.org/abs/math/0111205v1)

Construct the modular center and compute its dimension and both Gauss sums over any algebraically closed field with nonzero categorical dimension.

[Paper 17 · scope and proofs](../../docs/papers/Morita.md#p17)
-/

open CatLib

-- Theorem 1.2. The spherical center is modular, with
-- `dim Z(C) = dim(C) ^ 2` and `τ⁺(Z(C)) = τ⁻(Z(C)) = dim(C)`.
#check FusionCenter.modularCenterOfNonzero
#check FusionCenter.quantumDouble
#check FusionCenter.spherical_dimension_sum

-- Characteristic-zero and complex specializations.
#check SphericalFusionCategory.modularCenterOver
#check FusionCenter.center_ribbon_globalDimension_square_over
#check FusionCenter.center_gaussSums
