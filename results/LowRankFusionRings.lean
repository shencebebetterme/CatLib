/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 16:58:32 +08:00
-/
module

public import CatLib.Classification.Modular.WZW

public import CatLib.Classification.RankTwo.MainTheorem
public import CatLib.Classification.RankThree.MainTheorem
public import CatLib.Classification.RankThree.Consequences
public import CatLib.Classification.RankFour.Braiding
public import CatLib.Classification.RankFour.DualPairSpherical
public import CatLib.Classification.RankFour.Invertible
public import CatLib.Classification.RankFour.NearGroupBound
public import CatLib.Classification.RankFour.SphericalDescent
public import CatLib.Classification.RankFive.CategoricalBounds
public import CatLib.Models.RankFour.Dimensions
public import CatLib.Models.RankFour.Membership
public import CatLib.Models.RankSix.CategoricalBounds
public import CatLib.Models.RankSix.Subrings

/-! # Low-rank Grothendieck rings and obstructions to categorification

Ranks two, three and four have classification theorems over `ℂ`.
The [rank-four proof](../CatLib/Classification/RankFour/Classification.lean)
also identifies the distinguished basis of the Grothendieck ring.
For ranks five and six, distinguish restrictions on arbitrary fusion categories
from bounds that require membership in a particular list of tables.
-/

/-! ## Ranks two and three -/

-- Every complex rank-two fusion category admits a spherical structure.
-- A based isomorphism sends the generator of `K 0` or `K 1` to the nonunit
-- simple class `x`, so `x ^ 2 = 1` or `x ^ 2 = 1 + x` in the Grothendieck ring.
#check CatLib.RankTwo.SphericalCover.rankTwo_admits_spherical
#check CatLib.RankTwo.classification

-- Exactly one of the five tables represents the given rank-three category.
-- The category admits a spherical structure, and every table has a unitary realization.
#check CatLib.RankThree.Model
#check CatLib.RankThree.theorem_1_1

-- Rational global FP dimension is equivalent to weak integrality. In that case
-- only the pointed, Ising and Rep(S₃) tables occur.
#check CatLib.RankThree.rational_globalFPDim_iff_weaklyIntegral
#check CatLib.RankThree.weaklyIntegral_classification_iff

-- The global FP dimension determines the based ring. The maximum
-- `6 + 2 * Real.sqrt 3` occurs precisely for the even E₆ table.
#check CatLib.RankThree.categorification_iff_globalFPDim_eq
#check CatLib.RankThree.category_sharp_global_dimension

-- A fusion coefficient of `2` also characterizes this table.
#check CatLib.RankThree.fusionMultiplicity_le_two
#check CatLib.RankThree.exists_multiplicity_two_iff

-- Combine the multiplicity and dimension criteria with irrationality of √3 as in
-- Tests/Readme.lean to deduce multiplicity-freeness in the rational case.

/-! ## Rank four -/

-- Over an algebraically closed field, number the unit by `0`. Duality
-- is either `id` or `pairDual`, and both normal forms give commutative rings.
#check CatLib.RankFour.category_normal_forms
#check CatLib.RankFour.grothendieckRing_mul_comm

-- Over `ℂ`, a non-self-dual simple suffices for sphericality. When all simples
-- are self-dual, the condition `∀ i j k, categoryTable ℂ e i j k ≤ 1` suffices.
#check CatLib.RankFour.nonselfdual_spherical
#check CatLib.RankFour.spherical_of_selfDual_multiplicityFree

-- Pointed categories have the cyclic or Klein four table. In the spherical
-- near-group case over the cyclic group of order three, the coefficient
-- of the noninvertible simple in its square satisfies `m = 0 ∨ m = 2 ∨ m = 3 ∨ m = 6`.
#check CatLib.RankFour.category_pointed_iff
#check CatLib.RankFour.nearGroup_parameter

-- Every complex rank-four fusion category admits a spherical structure
-- and realizes exactly one of the fifteen tables. Its global FP dimension
-- is at most `24 + 12 * Real.sqrt 3`, with equality only for `.nearGroupC3Six`.
#check CatLib.RankFour.spherical_of_rank_four
#check CatLib.RankFour.classification_of_rank_four
#check CatLib.RankFour.grothendieck_ring_iso_table_one
#check CatLib.RankFour.rank_four_sharp_bounds
#check CatLib.RankFour.Model.card
#check CatLib.RankFour.Model.represents_iff
#check CatLib.RankFour.Model.unique_of_represents
#check CatLib.RankFour.Model.spectral_dimension_bound

-- Exactly eight tables admit braided realizations. Each also admits a
-- ribbon realization. These statements classify the underlying rings.
#check CatLib.RankFour.Model.braided_realization_iff
#check CatLib.RankFour.Model.ribbon_realization_iff
#check CatLib.RankFour.braided_classification_of_rank_four

/-! ## Rank five -/

-- No rank-five fusion table admits an Ising or even E₆ based subring.
-- The obstruction also applies to the numbered simples of any complex
-- rank-five fusion category, independently of the list below.
#check CatLib.RankFive.excludes_ising_and_halfE6
#check CatLib.RankFive.category_excludes_ising_and_halfE6

-- The `17` listed tables are pairwise nonisomorphic. A categorification
-- of one of them has global dimension at most `48 + 24 * Real.sqrt 3`,
-- with equality precisely for `.izumiEquivariantization`.
#check CatLib.RankFive.model_count
#check CatLib.RankFive.eq_of_isomorphic
#check CatLib.RankFive.global_bound_of_categorification

/-! ## Rank six -/

-- The `61` listed tables are pairwise nonisomorphic. The largest coefficient
-- is `40`. The same row, `.nearGroupC5`, attains the dimension bound
-- `810 + 360 * Real.sqrt 5` for categorifications of listed tables.
#check CatLib.RankSix.model_count
#check CatLib.RankSix.eq_of_isomorphic
#check CatLib.RankSix.sharp_multiplicity
#check CatLib.RankSix.global_bound_of_categorification

-- Exactly `27` entries contain a closed three-element subset. The incidence
-- counts for the five rank-three models are `[4, 8, 6, 9, 2]`, with overlaps.
#check CatLib.RankSix.rank_three_subring_count
#check CatLib.RankSix.rank_three_subring_types
#check CatLib.RankSix.rank_three_incidence

/-! ## Prime modular categories in ranks two through five

A prime complex modular category in this range categorifies a unique
entry of the rank-two to rank-five catalogs. Its rank, number of
invertible simples and number of self-dual simples determine the
based ring.
-/

#check CatLib.categoryFusionSystem
#check CatLib.categorification_iff_relabels
#check CatLib.FusionRulesEquiv.nonempty_iff_relabels
#check ModularData.IsPremodularData.dim_sq_and_twist_sq_of_isUnit_det
#check CatLib.PrimeModularRule.card
#check CatLib.PrimeModularRule.eq_of_relabels
#check CatLib.FusionCenter.premodularData
#check CatLib.FusionCenter.congruenceData
#check CatLib.RibbonStructure.isPrimeModular_iff
#check ModularData.IsCongruenceData.isStandardRule
#check CatLib.RibbonStructure.IsPrimeModular.grothendieck_ring_classification
#check CatLib.RibbonStructure.IsPrimeModular.fusionRulesEquiv_iff_signature

-- Rank factors, the rank-four test and the twelve actual WZW models.
#check CatLib.ClosedSimpleClasses.rank_factors
#check CatLib.RibbonStructure.isPrimeModular_of_prime_rank
#check CatLib.RibbonStructure.isPrimeModular_of_rank_four
#check CatLib.WZW.EvenOrthogonalEight.levelOne
#check CatLib.WZW.SpecialLinearThree.integral_mem
#check CatLib.WZW.SpecialLinearThree.integral_table
#check CatLib.WZW.SpecialLinearThree.integral_prime
#check CatLib.PrimeModularRule.model
#check CatLib.PrimeModularRule.Model.rank
#check CatLib.PrimeModularRule.Model.unique
#check CatLib.PrimeModularRule.model_pointed
#check CatLib.PrimeModularRule.model_weaklyIntegral
#check CatLib.RibbonStructure.IsPrimeModular.wzw_classification
