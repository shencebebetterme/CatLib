module

public import CatLib.NumberTheory.OstrikDNumber
public import CatLib.NumberTheory.KroneckerWeber
public import CatLib.FusionCategory.Dimension.GaloisConjugate
public import CatLib.FusionCategory.Dimension.GaloisDimension
public import CatLib.FusionCategory.Dimension.SphericalGlobalDNumber
public import CatLib.FusionCategory.Dimension.CharacterDNumber
public import CatLib.FusionCategory.Dimension.PositiveCharacter
public import CatLib.FusionCategory.Dimension.PerronField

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
