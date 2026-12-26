/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 02:31:44 +08:00
-/
module

public import CatLib.FusionCategory.Codegree.Finiteness
public import CatLib.FusionCategory.Codegree.PrimeNorm
public import CatLib.FusionCategory.Codegree.SafePrime
public import CatLib.FusionCategory.Codegree.Fibonacci
public import CatLib.FusionCategory.Codegree.PrimeClassification
public import CatLib.FusionCategory.Codegree.PrimeUnits

/-! # Norm, trace, and formal codegrees of fusion categories

Andrew Schopieray, arXiv:2005.13760v1. Theorems 4.13 and 5.12 include
spherical equivalences to the Fibonacci models and their mixed product.
-/

open CatLib CatLib.Codegree

-- Sections 2 and 3. Absolute norms and bounded families.
#check degree_finrank
#check norm_gen
#check fieldNorm_pow
#check sum_bound
#check product_bound
#check rank_bound
#check dimension_bounds
#check rank_le_norm
#check fp_conjugate
#check dimension_div_perron
#check perron_bound
#check finite_norm
#check coefficient_bound
#check finite_coefficient

-- Section 4. Divisibility, reciprocal moments and irreducible characters.
#check isIntegral_div_iff_dNumber_norm_dvd
#check divides_nat_iff
#check indivisible_iff
#check denominator
#check integral_multiplier
#check trace_integral
#check Block.orthogonal
#check Block.exhaust
#check Block.dimension
#check character_block
#check schur_pair
#check Codegree.support
#check Orbit.exists_orbit
#check Orbit.positive
#check Orbit.exhaust
#check Orbit.rank
#check Orbit.comm
#check of_representation
#check of_character
#check of_perron
#check of_spherical
#check Witness.transitive
#check Witness.commutative
#check indivisible
#check Orbit.large_power
#check Witness.large_prime_power
#check Witness.degree_le_two
#check Witness.quadratic
#check perron_rank_two
#check Witness.fibonacci
#check squarefree_codegrees

-- Section 5.1. The safe prime theorem.
#check cross_character
#check character_bound
#check log_gap
#check stable_trace_gap
#check agree_on_perron
#check perron_degree_bound
#check prime_exponent
#check perron_degree_dvd
#check perron_degree_one
#check safe_prime_dimension
#check safe_prime_norm

-- Section 5.2. Prime dimension and prime norm.
#check prime_degenerate
#check square_orbit
#check prime_orbit
#check PrimeData.rank
#check PrimeData.orbit
#check PrimeData.twist_p
#check PrimeData.shifted
#check PrimeData.gauss_square
#check PrimeData.gauss_negative
#check PrimeData.higher_sign
#check PrimeData.fourier_zero
#check PrimeData.vacuum_mass
#check PrimeData.vacuum_only
#check PrimeData.fixed
#check prime_data
#check prime_pointed_of_fixed
#check prime_modular_small
#check prime_modular_large
#check prime_braided
#check PrimeData.golden
#check PrimeData.sum_codegrees
#check FusionCenter.table_norm
#check RankFour.norm_twenty_five
#check five_product
#check prime_global_dimension
#check prime_global_norm

-- Theorem 4.13 with a pivotal equivalence to the Fibonacci models.
#check ChannelComparison.Basis.tensorRecognition
#check subsingleton_pivotal_of_squares
#check PivotallyEquivalent
#check pivotallyEquivalent_of_unique
#check Fibonacci.Split.tensor_form
#check Fibonacci.Split.TensorForm.conjugate
#check Fibonacci.Split.root_exchange
#check Fibonacci.Split.pivotal_forms
#check Fibonacci.tau_fp
#check Fibonacci.unique_pivot
#check Fibonacci.recognition
#check fibonacci_of_presentation
#check squarefree_spherical

-- Theorem 5.12 with spherical equivalences, including the dimension-five product.
#check ClosedSimpleClasses.ExactFactorization.categoricalDim_mul
#check ClosedSimpleClasses.ExactFactorization.withModels
#check PivotalStructure.restrict_injective
#check ClosedSimpleClasses.ExactFactorization.sphericalModels
#check Fibonacci.SquareFactors.of_model
#check Fibonacci.SquareFactors.exact_pair
#check Fibonacci.SquareFactors.factor_form
#check Fibonacci.mass_equiv
#check Fibonacci.mass_conjugate
#check Fibonacci.mass_standard
#check Fibonacci.mass_other
#check Fibonacci.opposite_forms
#check Fibonacci.mixed_factors
#check Fibonacci.IsMixedProduct
#check Fibonacci.mixed_product
#check prime_spherical
#check prime_spherical_sum

-- Lemma 5.1 through Proposition 5.4. Arbitrary irreducible representations.
#check prime_cyclotomic_descent
#check Witness.div_prime
#check formal_units
#check formal_degree_lt
#check formal_prime_field
#check formal_degree_dvd
#check InducedUnit.transfer_irreducible
#check InducedUnit.transfer_codegree
#check InducedUnit.unique_transfer
#check InducedUnit.support_trace
#check realField
#check formal_unit
#check real_unit
#check unit_sum
