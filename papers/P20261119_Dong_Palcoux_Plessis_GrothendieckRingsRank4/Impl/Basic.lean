/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:39:18 +08:00
-/
module

public import CatLib.Classification.RankFour.Invertible
public import CatLib.Classification.RankFour.Moments
public import CatLib.Classification.RankFour.NormalForm
public import CatLib.Classification.RankFour.QuarticPrimitiveRatio
public import CatLib.Classification.RankFour.RTwoObstruction
public import CatLib.Classification.RankFour.Signs
public import CatLib.Classification.RankFour.SphericalDescent
public import CatLib.FusionCategory.Grothendieck.NearGroup
public import CatLib.FusionCategory.Indicators.InvertibleIndicator
public import CatLib.FusionCategory.Indicators.PolynomialInduction
public import CatLib.FusionRing.Table.LeftMultiplication
public import CatLib.Models.RankFour.FibonacciProductUnitary
public import CatLib.Models.RankFour.Pointed
public import CatLib.NumberTheory.DNumberQuotientNorm
public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.CubicSphericality
public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.PseudoUnitaryRealization
public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.MultiplicityOne
public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.QuadraticModularCharacters
public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.QuadraticProfileDescent

/-! # Grothendieck rings of complex fusion categories of rank four

Jingcheng Dong, Sébastien Palcoux and Arnaud Plessis, version 2 of
[Grothendieck rings of fusion categories of rank four](https://hexagonmath.org/pdf/2611.00645v2).

This reader includes the unconditional dimension dichotomy, sphericality
and pseudo-unitary realization. For classification into the fifteen based
rings and the sharp bounds from the large Table 1 census, import `papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.Full`.
-/

open CatLib CatLib.RankFour Papers.Rank4

-- §2. Scalar conjugation, the based ring and Ostrik's divisibility test.
#check FusionCategory.conjugate
#check conjugate_fusionMultiplicity
#check conjugate_categoricalDim
#check pseudoUnitary_conjugate_of_dimension
#check isDNumber_iff_minpoly_coeff_dvd
-- Lemma 2.6, the algebraic-integrality criterion in the quotient field.
#check isIntegral_div_iff_quotient_norm_integer

-- §3.1–2. Signed lifts, spherical descent, and the cubic Galois pairing.
#check selfDualPresentation
#check grothendieckRing_mul_comm
#check Parameters.absolute_rigidity
#check spherical_of_equal_casimir_trace
#check CatLib.galois_codegree_ratio_le
#check cubic_galois_pairing_congruence
#check cubic_pairing_excludes
#check QuadraticSpectrumData.rational_complements_excluded
#check spherical_of_cubic

-- §3.3. The conductor estimates for the actual center matrices.
#check CatLib.FusionCenter.pivotalDimension_mem_twistLevelField
#check CatLib.CongruenceProjection.projected_norm_sq_le
#check CatLib.SelfDualSphericalization.ordinary_signed_conductor_bounds

-- §3.4. The conductor bounds give seven dimensions, four signed profiles,
-- and a single possible based ring, with its two specified global dimensions.
#check QuadraticConductor.signed_dimension_lt_nine
#check QuadraticConductor.seven_dimensions
#check QuadraticConductor.four_profiles
#check QuadraticConductor.quadratic_estimates_of_center_congruence
#check QuadraticConductor.exceptional_of_quadratic_conductors
#check QuadraticConductor.fibonacci_product_of_conductor_estimates

-- §3.5. Injectivity, six weighted profiles and the conductor bound.
#check QuarticPrimitive.ratio_injective
#check QuarticProfiles.census_six
#check quartic_conductor_obstruction
#check conductorBounds

-- Theorem 3.1 and Corollary 3.2. Dimension roots and the exceptional model.
#check CatLib.RankFour.spherical_of_rank_four
#check rank_four_dimension_dichotomy
#check sphericality_and_galois_dichotomy
#check pseudoUnitary_realization_of_rank_four
#check category_dimension_roots
#check FibonacciProduct.pseudoUnitary
#check FibonacciProduct.represents
#check FibonacciProduct.unitary_represents

-- §4. The polynomial bound and fourth-indicator exclusion of R₂ (Example 4.7).
#check polynomial_twist_bound
#check CatLib.FusionCenter.polynomial_induction_bound
#check CatLib.FusionCenter.inducedSimple_fourth_bound
#check RTwo.excluded
#check invertible_rotation_indicator

-- §§5–6 and Table 1. Multiplicity one, distinct rows and the pointed realizations.
#check leftMultiplications_commute_iff
#check classification_of_multiplicity_one
#check Model.eq_of_table_isomorphic
#check kleinFour_realization
#check cyclicFour_realization
