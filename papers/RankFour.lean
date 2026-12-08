module

public import CatLib.FusionCategory.Grothendieck.NearGroup
public import CatLib.FusionCategory.Indicators.InvertibleIndicator

public import CatLib.Classification.RankFour.NormalForm
public import CatLib.Classification.RankFour.Signs
public import CatLib.Classification.RankFour.Moments
public import CatLib.Classification.RankFour.Invertible
public import CatLib.Classification.RankFour.SphericalDescent
public import CatLib.Models.RankFour.Dimensions
public import CatLib.Models.RankFour.Pointed
public import papers.Rank4.Sphericality
public import papers.Rank4.OstrikSurvivors
public import papers.Rank4.MultiplicityOne
public import papers.Rank4.Classification

/-! # Grothendieck rings of complex fusion categories of rank four

Sébastien Palcoux, <https://hexagonmath.org/2611.00645v1>.
Theorem 12.3 proves that every rank-four complex fusion category admits a
spherical structure. The proofs for the quadratic, cubic and quartic Perron
fields use the signed census below global Frobenius–Perron dimension 1000.
Theorem 1.1 identifies the integral Grothendieck ring of every rank-four
complex fusion category, with its basis of simple classes, with exactly one
of the fifteen rings in Table 1.
-/

open CatLib.RankFour

-- §2, equation (2.1) and Lemma 2.1. Read off the ten coefficients from
-- the table of simples. Multiplication in the Grothendieck ring commutes.
#check selfDualPresentation
#check grothendieckRing_mul_comm

-- Lemma 2.3 and Corollary 2.5. Absolute values and equality of the
-- Casimir traces determine the signed tensor up to a change of basis signs.
#check Parameters.absolute_rigidity
#check Parameters.trace_rigidity
#check spherical_of_equal_casimir_trace
#check spherical_of_selfDual_multiplicityFree

-- §§3–4. The moment estimate and the six-parameter dual-pair presentation.
#check squared_moments_bound
#check CatLib.invertible_rotation_indicator
#check dualPairPresentation
#check dualPair_normal_form

-- §5. When precisely one simple lies outside the group, its square
-- contains each group element once. This part of the argument works in all ranks.
#check CatLib.category_nearGroup_square
#check category_pointed_iff

-- §§7–9. Sphericality in the three possible Perron-field degrees.
#check Papers.Rank4.spherical_of_quadratic_perron
#check Papers.Rank4.spherical_of_cubic
#check Papers.Rank4.spherical_of_quartic

-- §§11–12. Every category enters one of the two associativity searches.
-- The final inequality rules out the last pair of quartic candidates.
#check category_census
#check last_candidates_excluded
#check Papers.Rank4.final_factor_quotient_isIntegral
#check Papers.Rank4.spherical_of_globalFPDim_lt_1000
#check spherical_of_not_selfDualSimples
#check Papers.Rank4.spherical_of_nonunit_invertible
#check Papers.Rank4.spherical_of_rank_four

-- §13, Table 1. Based rings, pointed realizations, and the two sharp bounds.
#check Model.table
#check Model.table_laws
#check Model.represents_iff
#check nearGroup_three_dvd
#check Papers.Rank4.classification_of_multiplicity_one
#check Papers.Rank4.classification_of_nonselfdual
#check Papers.Rank4.classification_of_selfDual_invertible
#check Papers.Rank4.classification_of_rank_four
#check Papers.Rank4.grothendieck_ring_iso_table_one
#check Model.eq_of_table_isomorphic
#check kleinFour_realization
#check cyclicFour_realization
#check Model.multiplicity_bound
#check Model.spectral_dimension_bound
