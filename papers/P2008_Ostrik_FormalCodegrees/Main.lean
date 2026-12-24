/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.FusionCategory.Dimension.CategoricalDNumber
public import CatLib.FusionCategory.Dimension.PerronDNumber
public import CatLib.FusionCategory.Sphericalization.IntrinsicDNumber

/-! # On formal codegrees of fusion categories

Victor Ostrik (2008). [Source](https://arxiv.org/abs/0810.3242v2)

Prove the d-number property of multifusion formal codegrees, both global
dimensions of a fusion category and squared norms of braided simples.

[Paper 32 · scope and proofs](../../docs/papers/Fusion.md#p32)
-/

open CatLib

-- Theorem 1.2. Restrict to a nonzero diagonal block, preserving the
-- Schur scalar. The category can have a decomposable tensor unit.
#check CornerRepresentation.trace_compress
#check CornerRepresentation.irreducible
#check Codegree.formal_corner
#check BlockMorita.diagonalLabels_dual
#check BlockMorita.exists_nonzero_unit_summand
#check BlockMorita.diagonalRepresentation
#check BlockMorita.diagonalRepresentation_irreducible
#check BlockMorita.diagonalRepresentation_codegree
#check InducedUnit.multifusionCodegree_isDNumber

-- Transport the result from complex fusion rules and algebraic matrices.
-- Neither irreducible representations nor the base field have to be complex.
#check IsDNumberIn
#check IsDNumber.map_algebraicNumbers
#check ActionSpan.irreducible_map
#check Codegree.formalOver_isDNumberIn
#check Codegree.schur_action_over
#check MultifusionCategory.complexCodegree_isDNumber
#check MultifusionCategory.formalCodegree
#check MultifusionCategory.formalCodegree_action
#check MultifusionCategory.formalCodegree_isDNumber

-- Theorem 1.2 for fusion categories over ℂ. The representation can have
-- any positive finite dimension. No spherical structure is supplied.
#check InducedUnit.representationCodegree_isDNumber
#check InducedUnit.representationCodegree_conditions
#check IntrinsicSphericalization.intrinsicDimension_isDNumber

-- Corollaries 1.3 and 1.4. The Perron character computes the first
-- dimension. The spherical center normalizes the second one.
#check FusionCategory.perron_codegree
#check FusionCategory.globalFPDim_isDNumber
#check ModularDatum.integral_dimension_ratios
#check ModularDatum.normalization_isDNumber
#check FusionCenter.spherical_dimension_isDNumber
#check FusionCenter.CanonicalCover.categoricalDimension_twice
#check FusionCenter.categoricalDimOfIso_isDNumber

-- Theorem 1.8. A braiding on the base lifts to its canonical cover.
#check ModularDatum.dimension_isDNumber
#check FusionCenter.modular_simple_dimension_isDNumber
#check FusionCenter.central_simple_dimension_isDNumber
#check FusionCenter.CanonicalCover.exists_simple_dimension
#check FusionCenter.CanonicalCover.braiding
#check FusionCenter.braided_squaredNorm_isDNumber
