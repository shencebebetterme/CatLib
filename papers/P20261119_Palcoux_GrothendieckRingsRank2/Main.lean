/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:04 +08:00
-/
module

public import CatLib.Models.Fibonacci.UnitaryModular

public import CatLib.Classification.RankTwo.MainTheorem
public import CatLib.Classification.RankTwo.SphericalCover.SphericalCoverSection
public import CatLib.Classification.RankTwo.Pivotal.BraidedPivotBraid
public import CatLib.Classification.RankTwo.Center.CenterBraiding
public import CatLib.FusionCategory.Center.DimensionSquare
public import CatLib.Classification.RankTwo.Center.CenterMaschke
public import CatLib.Classification.RankTwo.Center.CenterClassification
public import CatLib.FusionCategory.Indicators.IndicatorSpherical
public import CatLib.FusionCategory.Dimension.RankTwo
public import CatLib.CategoryTheory.Semisimple.RightAdjoint

/-! # Grothendieck rings of complex fusion categories of rank two

Reading guide to [Palcoux, rank 2](https://hexagonmath.org/pdf/2611.00641v1).
The notation `K n` denotes the integral quadratic ring with generator `ω`
and relation `ω² = 1 + nω`. The generator represents the nonunit simple.

[Proof coverage for ranks two through four](../../docs/papers/GrothendieckRings.md#proof-coverage)
-/

open CatLib.RankTwo

-- §1. The normal form, followed by the classification and its two examples (Theorem 1.1).
#check K
#check grothendieck_normal_form
#check classification
#check SphericalCover.rankTwo_admits_spherical
#check parity_realization
#check fibonacci_realization
#check CatLib.Fibonacci.hilbertEquivalence
#check CatLib.Fibonacci.hilbert_sMatrix
-- The same two examples with multiplication recorded on their numbered simple bases.
#check parity_categoryTable
#check fibonacci_categoryTable
#check pointed_fibonacci_distinct

-- §2. Equation (2.1) forces one of the two signed multiplicities to vanish.
-- The resulting monoidal section of the cover realizes Proposition 2.1.
#check SphericalCover.rankTwo_dimension_quotient
#check lift_purity
#check SphericalCover.sphericalSection
#check SphericalCover.sphericalSectionForgetIso

-- §3. The Gram matrix (3.1) determines the four columns of central restriction.
-- The trace of the two remaining twists gives the bound on n.
#check Presentation.underlyingInductionIso
#check Presentation.gram
#check induction_columns
#check coefficient_le_one_of_twist_trace
#check Presentation.coefficient_le_one
