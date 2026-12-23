/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 23:48:00 +08:00
-/
module

public import CatLib.FusionCategory.Core.Core
public import CatLib.FusionCategory.Core.Condensation
public import CatLib.FusionCategory.Core.SmallDimensions
public import CatLib.FusionCategory.PrimeDegrees.Burnside
public import CatLib.FusionCategory.Core.SMatrix
public import CatLib.FusionCategory.Core.PointedCore

/-! # Natale, The core of a weakly group-theoretical braided fusion category -/

open CatLib CatLib.ClosedSimpleClasses

-- §§2–3. Tannakian subcategories and the obstruction from a perfect category.
#check Tannakian
#check tannakian_iff
#check Characteristic
#check WeaklyAnisotropic
#check WeaklyAnisotropic.restrict
#check PerfectFusion.grading_or_trivial
#check PerfectFusion.obstruction
#check PerfectFusion.tannakian

-- §4. Theorem 4.1 and the integral objects of the core.
#check tannakian_in_minimal
#check characteristic_tannakian
#check WeaklyAnisotropic.pointed
#check WeaklyAnisotropic.integral_pointed
#check WeaklyAnisotropic.radical
#check WeaklyAnisotropic.adjoint_le
#check WeaklyAnisotropic.square_two
#check WeaklyAnisotropic.generalized
#check WeaklyAnisotropic.nondegenerate

-- Theorem 4.2. Descent to a complement of the fermion.
#check WeaklyAnisotropic.orbit
#check PointedPicard.defect
#check PointedPicard.correct
#check PointedPicard.isotropic_orbit
#check AbelianThreeCocycle.Marking.onLabels_surjective
#check AbelianThreeCocycle.Marking.injective
#check Tannakian.self_one
#check FermionComplement.project
#check FermionComplement.weaklyAnisotropic
#check IsingSplittingOver
#check IsingSplitting
#check WeaklyAnisotropic.ising
#check WeaklyAnisotropic.classification

-- Theorem 1.1. Maximality is by inclusion.
#check CrossedBraiding.maximal_embedding
#check CrossedBraiding.larger_tannakian_containing_kernel
#check CrossedBraiding.neutral_weaklyAnisotropic
#check CrossedBraiding.neutral_weak
#check CrossedBraiding.neutral_integral
#check Deequivariantization.core
#check Deequivariantization.core_classification

-- §5. Theorem 5.1 and Corollaries 5.2 and 5.4.
#check ClosedSimpleClasses.cyclic_tower
#check FusionGrading.cyclic_tower
#check Deequivariantization.present
#check Deequivariantization.solvable_of_group
#check Deequivariantization.solvable_iff_maximal
#check Deequivariantization.solvable_iff_all
#check Witt.Model.condense_weak
#check Witt.Model.condense_integral
#check Witt.square_dvd
#check Witt.solvable_of_square_divisors
#check PrimeDegrees.solvable_of_two_prime_squarefree

-- §6. Theorem 1.2 via the common stabilizer.
#check DegreeTwo.common_stabilizer
#check DegreeTwo.centralizes_fixed
#check DegreeTwo.nilpotent_of_nondegenerate
#check DegreeTwo.groupTheoretical

-- Theorem 5.6. Solvability transferred by the S-matrix of the center.
#check FiniteGroupRepresentations.inflateFullyFaithful
#check FiniteGroupRepresentations.inflated_dim
#check FiniteGroupRepresentations.exists_inflated
#check FusionRulesEquiv.globalFPDim
#check FusionRulesEquiv.restrict
#check FusionRulesEquiv.ofEquivalence
#check FusionRulesEquiv.ofImage
#check FusionRulesEquiv.group_card
#check FusionRulesEquiv.quotient
#check FusionRulesEquiv.solvable_group_iff
#check SMatrixEquiv.dimension
#check SMatrixEquiv.normalized
#check SMatrixEquiv.rules
#check SMatrixEquiv.centralizer_test
#check SMatrixEquiv.centralizer
#check FusionRulesEquiv.solvable_of_symmetric
#check SMatrixEquiv.solvable_group
#check solvable_of_s_equivalent

-- Proposition 5.3 and Corollary 5.5. Two primes in the integral simple dimensions.
#check ConjugacyPrimes.subsingleton_of_fixed
#check ConjugacyPrimes.central_sylow
#check ConjugacyPrimes.center_support
#check ConjugacyPrimes.class_dvd
#check ConjugacyPrimes.solvable
#check FusionGrading.integral_constituent
#check FusionGrading.square_mem_integralSupport
#check FusionGrading.commutator_le_integralSupport
#check PrimeDegrees.orbit_constituent
#check PrimeDegrees.orbit_sum
#check CrossedBraiding.degreeLength_conj
#check CrossedBraiding.class_dvd_length
#check CrossedBraiding.class_multiple
#check PrimeDegrees.Supported.of_embedding
#check PrimeDegrees.Supported.descent
#check PrimeDegrees.Supported.class_dvd
#check PrimeDegrees.Supported.solvable
#check PrimeDegrees.support_reduction
#check PrimeDegrees.solvable_of_support_no_tannakian
#check PrimeDegrees.solvable_of_support
#check PrimeDegrees.solvable_of_two_prime_degrees
#check Deequivariantization.pointed_core
