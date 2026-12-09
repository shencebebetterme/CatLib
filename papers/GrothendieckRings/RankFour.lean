module

public import CatLib.FusionCategory.Grothendieck.NearGroup
public import CatLib.Classification.RankFour.NormalForm
public import CatLib.Classification.RankFour.Signs
public import CatLib.Classification.RankFour.Moments
public import CatLib.Classification.RankFour.Invertible
public import CatLib.Classification.RankFour.SphericalDescent
public import papers.GrothendieckRings.Rank4.PseudoUnitaryRealization
public import papers.GrothendieckRings.Rank4.UniformBounds
public import papers.GrothendieckRings.Rank4.TableOne
public import CatLib.Models.RankFour.FibonacciProductUnitary
public import papers.GrothendieckRings.Rank4.QuadraticProfileDescent
public import papers.GrothendieckRings.Rank4.CyclotomicClassification
public import papers.GrothendieckRings.Rank4.MultiplicityOne
public import papers.GrothendieckRings.Rank4.OstrikSurvivors
public import CatLib.FusionCategory.Indicators.PolynomialInduction
public import CatLib.FusionCategory.Indicators.InvertibleIndicator
public import CatLib.FusionRing.Table.LeftMultiplication
public import CatLib.NumberTheory.DNumberQuotientNorm
public import CatLib.Models.RankFour.Pointed

/-! # Grothendieck rings of complex fusion categories of rank four

Jingcheng Dong, Sébastien Palcoux and Arnaud Plessis, version 2 of
[Grothendieck rings of fusion categories of rank four](https://hexagonmath.org/pdf/2611.00645v2).

Theorem 3.1 has two conclusions. Every rank-four category admits a spherical
structure. It has a pseudo-unitary Galois conjugate unless
it has global dimension five and the based ring of the Fibonacci product.
The unconditional Lean proof of the Galois alternative uses the fifteen
independently classified tables. Corollary 3.2 constructs an actual pseudo-unitary model
in both cases. The exceptional model uses a product of two Fibonacci
recoupling systems.

The direct v2 proof derives the dimension dichotomy from the center congruence
representation and its cyclotomic Galois symmetry, then applies the census.
The existence of that representation with its Galois symmetry is an explicit
hypothesis of the direct theorem.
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
#check cubic_conjugate_dimension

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

-- §3.5. Exact weighted moments and the discriminant sieve for the quartic ratio.
#check QuarticProfiles.census_counts
#check QuarticProfiles.census_six
#check QuarticProfiles.six_traces
#check QuarticPrimitive.ratio_injective
#check quartic_conductor_obstruction
#check quartic_dirichlet_obstruction
#check quartic_estimate_of_cyclotomic_congruence
#check spherical_of_quartic_signed_conductors

-- Theorem 3.1 and Corollary 3.2.
#check spherical_of_quadratic_perron
#check spherical_of_quartic
#check spherical_of_rank_four
#check category_dimension_roots
#check rank_four_dimension_dichotomy
#check rank_four_galois_dichotomy
#check sphericality_and_galois_dichotomy
#check sphericality_and_galois_dichotomy_of_center_cyclotomic
#check FibonacciProduct.pseudoUnitary
#check FibonacciProduct.represents
#check FibonacciProduct.unitary_represents
#check pseudoUnitary_realization_of_rank_four
#check categorifiable_rank_four_has_pseudoUnitary_realization

-- §4. The polynomial bound and fourth-indicator exclusion of R₂ (Example 4.7).
#check polynomial_twist_bound
#check CatLib.FusionCenter.polynomial_induction_bound
#check CatLib.FusionCenter.inducedSimple_fourth_bound
#check RTwo.excluded
#check invertible_rotation_indicator

-- §§5–6 and Table 1. The uniform bounds feed the census. The based
-- equivalence takes the distinguished integral basis to the simple classes.
#check rank_four_uniform_bounds
#check leftMultiplications_commute_iff
#check classification_of_nonselfdual
#check classification_of_selfDual_invertible
#check classification_of_multiplicity_one
#check classification_of_rank_four
#check grothendieck_ring_iso_table_one
#check grothendieck_ring_iso_table_one_of_center_cyclotomic
#check unique_table_one_row
#check rank_four_sharp_bounds
#check Model.eq_of_table_isomorphic
#check kleinFour_realization
#check cyclicFour_realization
