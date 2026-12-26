/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 02:31:45 +08:00
-/
module

import CatLib.FusionCategory.Codegree.Finiteness
import CatLib.FusionCategory.Codegree.PrimeNorm
import CatLib.FusionCategory.Codegree.SafePrime
import CatLib.FusionCategory.Codegree.Fibonacci
import CatLib.FusionCategory.Codegree.PrimeClassification
import CatLib.FusionCategory.Codegree.PrimeUnits

/-! # Norm, trace, and formal codegrees of fusion categories

Andrew Schopieray, arXiv:2005.13760v1. Theorems 4.13 and 5.12 include
spherical equivalences to the Fibonacci models and their mixed product.
-/

open CatLib CatLib.Codegree

-- Sections 2 and 3. Absolute norms and bounded families.
#print axioms degree_finrank
#print axioms norm_gen
#print axioms fieldNorm_pow
#print axioms sum_bound
#print axioms product_bound
#print axioms rank_bound
#print axioms dimension_bounds
#print axioms rank_le_norm
#print axioms fp_conjugate
#print axioms dimension_div_perron
#print axioms perron_bound
#print axioms finite_norm
#print axioms coefficient_bound
#print axioms finite_coefficient

-- Section 4. Divisibility, reciprocal moments and irreducible characters.
#print axioms isIntegral_div_iff_dNumber_norm_dvd
#print axioms divides_nat_iff
#print axioms indivisible_iff
#print axioms denominator
#print axioms integral_multiplier
#print axioms trace_integral
#print axioms Block.orthogonal
#print axioms Block.exhaust
#print axioms Block.dimension
#print axioms character_block
#print axioms schur_pair
#print axioms Codegree.support
#print axioms Orbit.exists_orbit
#print axioms Orbit.positive
#print axioms Orbit.exhaust
#print axioms Orbit.rank
#print axioms Orbit.comm
#print axioms of_representation
#print axioms of_character
#print axioms of_perron
#print axioms of_spherical
#print axioms Witness.transitive
#print axioms Witness.commutative
#print axioms indivisible
#print axioms Orbit.large_power
#print axioms Witness.large_prime_power
#print axioms Witness.degree_le_two
#print axioms Witness.quadratic
#print axioms perron_rank_two
#print axioms Witness.fibonacci
#print axioms squarefree_codegrees

-- Section 5.1. The safe prime theorem.
#print axioms cross_character
#print axioms character_bound
#print axioms log_gap
#print axioms stable_trace_gap
#print axioms agree_on_perron
#print axioms perron_degree_bound
#print axioms prime_exponent
#print axioms perron_degree_dvd
#print axioms perron_degree_one
#print axioms safe_prime_dimension
#print axioms safe_prime_norm

-- Section 5.2. Prime dimension and prime norm.
#print axioms prime_degenerate
#print axioms square_orbit
#print axioms prime_orbit
#print axioms PrimeData.rank
#print axioms PrimeData.orbit
#print axioms PrimeData.twist_p
#print axioms PrimeData.shifted
#print axioms PrimeData.gauss_square
#print axioms PrimeData.gauss_negative
#print axioms PrimeData.higher_sign
#print axioms PrimeData.fourier_zero
#print axioms PrimeData.vacuum_mass
#print axioms PrimeData.vacuum_only
#print axioms PrimeData.fixed
#print axioms prime_data
#print axioms prime_pointed_of_fixed
#print axioms prime_modular_small
#print axioms prime_modular_large
#print axioms prime_braided
#print axioms PrimeData.golden
#print axioms PrimeData.sum_codegrees
#print axioms FusionCenter.table_norm
#print axioms RankFour.norm_twenty_five
#print axioms five_product
#print axioms prime_global_dimension
#print axioms prime_global_norm

-- Theorem 4.13 with a pivotal equivalence to the Fibonacci models.
#print axioms ChannelComparison.Basis.tensorRecognition
#print axioms subsingleton_pivotal_of_squares
#print axioms PivotallyEquivalent
#print axioms pivotallyEquivalent_of_unique
#print axioms Fibonacci.Split.tensor_form
#print axioms Fibonacci.Split.TensorForm.conjugate
#print axioms Fibonacci.Split.root_exchange
#print axioms Fibonacci.Split.pivotal_forms
#print axioms Fibonacci.tau_fp
#print axioms Fibonacci.unique_pivot
#print axioms Fibonacci.recognition
#print axioms fibonacci_of_presentation
#print axioms squarefree_spherical

-- Theorem 5.12 with spherical equivalences, including the dimension-five product.
#print axioms ClosedSimpleClasses.ExactFactorization.categoricalDim_mul
#print axioms ClosedSimpleClasses.ExactFactorization.withModels
#print axioms PivotalStructure.restrict_injective
#print axioms ClosedSimpleClasses.ExactFactorization.sphericalModels
#print axioms Fibonacci.SquareFactors.of_model
#print axioms Fibonacci.SquareFactors.exact_pair
#print axioms Fibonacci.SquareFactors.factor_form
#print axioms Fibonacci.mass_equiv
#print axioms Fibonacci.mass_conjugate
#print axioms Fibonacci.mass_standard
#print axioms Fibonacci.mass_other
#print axioms Fibonacci.opposite_forms
#print axioms Fibonacci.mixed_factors
#print axioms Fibonacci.IsMixedProduct
#print axioms Fibonacci.mixed_product
#print axioms prime_spherical
#print axioms prime_spherical_sum

-- Lemma 5.1 through Proposition 5.4. Arbitrary irreducible representations.
#print axioms prime_cyclotomic_descent
#print axioms Witness.div_prime
#print axioms formal_units
#print axioms formal_degree_lt
#print axioms formal_prime_field
#print axioms formal_degree_dvd
#print axioms InducedUnit.transfer_irreducible
#print axioms InducedUnit.transfer_codegree
#print axioms InducedUnit.unique_transfer
#print axioms InducedUnit.support_trace
#print axioms realField
#print axioms formal_unit
#print axioms real_unit
#print axioms unit_sum
