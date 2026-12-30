/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 18:20:55 +08:00
-/
module

public import CatLib.NumberTheory.OstrikDNumber
public import CatLib.NumberTheory.KroneckerWeber
public import CatLib.FusionCategory.Dimension.GaloisConjugate
public import CatLib.FusionCategory.Dimension.GaloisDimension
public import CatLib.FusionCategory.Dimension.IntrinsicCyclotomic
public import CatLib.FusionCategory.Dimension.SphericalGlobalDNumber
public import CatLib.FusionCategory.Dimension.CharacterDNumber
public import CatLib.FusionCategory.Dimension.PositiveCharacter
public import CatLib.FusionCategory.Dimension.PerronField
public import CatLib.FusionCategory.Frobenius

/-! # Arithmetic of dimensions and formal codegrees

These tests relate the arithmetic of algebraic integers to dimensions of
objects in complex fusion categories. Here `σ` denotes a field automorphism.
-/

/-! ## Detecting d-numbers and cyclotomic integers -/

-- A d-number is an algebraic integer whose principal ideal is fixed by
-- Galois conjugation. Equivalently, each ratio `z / σ z` is integral.
#check CatLib.IsDNumber
#check CatLib.isDNumber_iff_integral_ratios

-- For the minimal polynomial `p` of degree `n`, Ostrik's criterion tests
-- `p.coeff 0 ^ i ∣ p.coeff (n - i) ^ n` for `1 ≤ i ≤ n`.
#check CatLib.OstrikCoefficientCriterion
#check CatLib.isDNumber_iff_minpoly_coeff_dvd

-- Cyclotomic integers lie in some `ℤ[ζ]`. For a quotient of d-numbers,
-- the criterion combines an integral norm with an abelian Galois field.
#check CatLib.IsCyclotomicInteger
#check CatLib.rationalKroneckerWeber
#check CatLib.isCyclotomicInteger_div_iff

/-! ## Conjugating a fusion category -/

-- Transporting scalars by `σ` preserves fusion multiplicities and hence
-- the global FP dimension. The categorical dimension is sent to its conjugate.
#check CatLib.FusionCategory.conjugate
#check CatLib.conjugate_fusionMultiplicity
#check CatLib.conjugate_globalFPDim
#check CatLib.conjugate_categoricalDim

-- The conjugate category is pseudo-unitary exactly when `σ(dim C) = FPdim C`.
-- The field of simple FP dimensions contains the global FP dimension and has
-- degree bounded by the number of distinct simple FP dimensions.
#check CatLib.pseudoUnitary_conjugate_iff_dimension
#check CatLib.simplePerronField_bounds

/-! ## Integrality from spherical structure -/

-- Values of complex Grothendieck ring characters are algebraic integers.
-- Every Galois conjugate of a spherical object dimension is real.
#check CatLib.grothendieck_character_isIntegral
#check CatLib.sphericalDimension_galois_real

-- For a spherical fusion category, the global categorical dimension
-- `∑ i, dim(i) ^ 2` and the formal codegrees `∑ i, χ([i]) * χ([iᘁ])`
-- of one-dimensional characters are d-numbers.
#check CatLib.sphericalGlobalDimension_isDNumber
#check CatLib.spherical_dualCodegree_isDNumber

-- The ratio `dim(C) / FPdim(C)` is an algebraic integer.
#check CatLib.spherical_global_dimension_quotient

/-! ## Frobenius divisibility -/

-- The intrinsic quotient is dim(C)² / |X|². The braided and pointed
-- theorems require no chosen pivotal structure.
#check CatLib.Frobenius.Divisibility
#check CatLib.Frobenius.divisibility_of_braided
#check CatLib.Frobenius.divisibility_of_pointed
#check CatLib.Frobenius.Divisibility.pivotal
#check CatLib.Frobenius.Divisibility.fpDim
#check CatLib.Frobenius.graded_divisibility_sqrt_of_braided

-- Finiteness for periodic rigid characters and the conditional
-- comparison at the exceptional primes of the trace field.
#check CatLib.Frobenius.External.rigidCharacters_finite
#check CatLib.Frobenius.External.Companion.integral_of_padic
#check CatLib.Frobenius.External.Companion.local_bound
#check CatLib.Frobenius.Sphere.configuration_of_companions
#check CatLib.Frobenius.External.Companion.integral_of_finite_fields
#check CatLib.Frobenius.Sphere.configuration_of_finite_fields

-- For a general category the power estimate is an explicit hypothesis.
#check CatLib.Frobenius.diagonal_action
#check CatLib.Frobenius.isIntegral_of_bounded_diagonal
#check CatLib.Frobenius.centralBounds_iff
#check CatLib.Frobenius.divisibility_of_central_bounds
#check CatLib.Frobenius.exceptionalPlaces_finite
#check CatLib.Frobenius.divisibility_of_exceptional_traces
#check CatLib.Frobenius.graded_divisibility_sqrt

#check CatLib.FusionCategory.intrinsicDim_arithmetic
#check CatLib.FusionCategory.intrinsicDim_cyclotomic
#check CatLib.FusionCategory.categoricalDimOfIso_arithmetic
