/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 23:48:00 +08:00
-/
module

import CatLib.FusionCategory.Core.Core
import CatLib.FusionCategory.Core.Condensation
import CatLib.FusionCategory.Core.SmallDimensions
import CatLib.FusionCategory.PrimeDegrees.Burnside
import CatLib.FusionCategory.Core.SMatrix
import CatLib.FusionCategory.Core.PointedCore

/-! # Natale, The core of a weakly group-theoretical braided fusion category -/

open CatLib CatLib.ClosedSimpleClasses

-- §§2–3. Tannakian subcategories and the obstruction from a perfect category.
#print axioms Tannakian
#print axioms tannakian_iff
#print axioms Characteristic
#print axioms WeaklyAnisotropic
#print axioms WeaklyAnisotropic.restrict
#print axioms PerfectFusion.grading_or_trivial
#print axioms PerfectFusion.obstruction
#print axioms PerfectFusion.tannakian

-- §4. Theorem 4.1 and the integral objects of the core.
#print axioms tannakian_in_minimal
#print axioms characteristic_tannakian
#print axioms WeaklyAnisotropic.pointed
#print axioms WeaklyAnisotropic.integral_pointed
#print axioms WeaklyAnisotropic.radical
#print axioms WeaklyAnisotropic.adjoint_le
#print axioms WeaklyAnisotropic.square_two
#print axioms WeaklyAnisotropic.generalized
#print axioms WeaklyAnisotropic.nondegenerate

-- Theorem 4.2. Descent to a complement of the fermion.
#print axioms WeaklyAnisotropic.orbit
#print axioms PointedPicard.defect
#print axioms PointedPicard.correct
#print axioms PointedPicard.isotropic_orbit
#print axioms AbelianThreeCocycle.Marking.onLabels_surjective
#print axioms AbelianThreeCocycle.Marking.injective
#print axioms Tannakian.self_one
#print axioms FermionComplement.project
#print axioms FermionComplement.weaklyAnisotropic
#print axioms IsingSplittingOver
#print axioms IsingSplitting
#print axioms WeaklyAnisotropic.ising
#print axioms WeaklyAnisotropic.classification

-- Theorem 1.1. Maximality is by inclusion.
#print axioms CrossedBraiding.maximal_embedding
#print axioms CrossedBraiding.larger_tannakian_containing_kernel
#print axioms CrossedBraiding.neutral_weaklyAnisotropic
#print axioms CrossedBraiding.neutral_weak
#print axioms CrossedBraiding.neutral_integral
#print axioms Deequivariantization.core
#print axioms Deequivariantization.core_classification

-- §5. Theorem 5.1 and Corollaries 5.2 and 5.4.
#print axioms ClosedSimpleClasses.cyclic_tower
#print axioms FusionGrading.cyclic_tower
#print axioms Deequivariantization.present
#print axioms Deequivariantization.solvable_of_group
#print axioms Deequivariantization.solvable_iff_maximal
#print axioms Deequivariantization.solvable_iff_all
#print axioms Witt.Model.condense_weak
#print axioms Witt.Model.condense_integral
#print axioms Witt.square_dvd
#print axioms Witt.solvable_of_square_divisors
#print axioms PrimeDegrees.solvable_of_two_prime_squarefree

-- §6. Theorem 1.2 via the common stabilizer.
#print axioms DegreeTwo.common_stabilizer
#print axioms DegreeTwo.centralizes_fixed
#print axioms DegreeTwo.nilpotent_of_nondegenerate
#print axioms DegreeTwo.groupTheoretical

-- Theorem 5.6. Solvability transferred by the S-matrix of the center.
#print axioms FiniteGroupRepresentations.inflateFullyFaithful
#print axioms FiniteGroupRepresentations.inflated_dim
#print axioms FiniteGroupRepresentations.exists_inflated
#print axioms FusionRulesEquiv.globalFPDim
#print axioms FusionRulesEquiv.restrict
#print axioms FusionRulesEquiv.ofEquivalence
#print axioms FusionRulesEquiv.ofImage
#print axioms FusionRulesEquiv.group_card
#print axioms FusionRulesEquiv.quotient
#print axioms FusionRulesEquiv.solvable_group_iff
#print axioms SMatrixEquiv.dimension
#print axioms SMatrixEquiv.normalized
#print axioms SMatrixEquiv.rules
#print axioms SMatrixEquiv.centralizer_test
#print axioms SMatrixEquiv.centralizer
#print axioms FusionRulesEquiv.solvable_of_symmetric
#print axioms SMatrixEquiv.solvable_group
#print axioms solvable_of_s_equivalent

-- Proposition 5.3 and Corollary 5.5. Two primes in the integral simple dimensions.
#print axioms ConjugacyPrimes.subsingleton_of_fixed
#print axioms ConjugacyPrimes.central_sylow
#print axioms ConjugacyPrimes.center_support
#print axioms ConjugacyPrimes.class_dvd
#print axioms ConjugacyPrimes.solvable
#print axioms FusionGrading.integral_constituent
#print axioms FusionGrading.square_mem_integralSupport
#print axioms FusionGrading.commutator_le_integralSupport
#print axioms PrimeDegrees.orbit_constituent
#print axioms PrimeDegrees.orbit_sum
#print axioms CrossedBraiding.degreeLength_conj
#print axioms CrossedBraiding.class_dvd_length
#print axioms CrossedBraiding.class_multiple
#print axioms PrimeDegrees.Supported.of_embedding
#print axioms PrimeDegrees.Supported.descent
#print axioms PrimeDegrees.Supported.class_dvd
#print axioms PrimeDegrees.Supported.solvable
#print axioms PrimeDegrees.support_reduction
#print axioms PrimeDegrees.solvable_of_support_no_tannakian
#print axioms PrimeDegrees.solvable_of_support
#print axioms PrimeDegrees.solvable_of_two_prime_degrees
#print axioms Deequivariantization.pointed_core
