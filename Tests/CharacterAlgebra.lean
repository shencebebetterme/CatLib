/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 16:02:28 +08:00
-/
module

import CatLib.FusionCategory.Characters.Semisimplicity
import CatLib.FusionCategory.Characters.Conjugacy.Maschke
import CatLib.FusionCategory.Characters.Conjugacy.FourierExample
import CatLib.FusionCategory.Characters.Conjugacy.Cyclotomic
import CatLib.FusionCategory.Characters.Conjugacy.Antipode
import CatLib.FusionCategory.Characters.Fourier.Trace
import CatLib.FusionCategory.Characters.Fourier.Unimodular
import CatLib.FusionCategory.Characters.Fourier.Duality
import CatLib.TensorCategory.CoendFactors

/-! # The monoidal center and the character algebra

Kenichi Shimizu, [arXiv:1504.01178v3](https://arxiv.org/abs/1504.01178v3).
-/

open CatLib FusionCenter

-- Sections 3.1–3.4. The adjoint algebra, action and convolution.
#print axioms CentralEnd.finiteAdjunction
#print axioms CentralEnd.inductionHomEquiv
#print axioms inductionHomEquiv_app
#print axioms TensorFunctor.inducedUnitAlgebra
#print axioms inducedUnit_mul_counit
#print axioms adjointAction
#print axioms inductionHomEquiv_action
#print axioms adjointAction_mul
#print axioms classFunctionEquiv
#print axioms classFunctionEquiv_apply
#print axioms classFunctionEquiv_mul

-- Section 3.5. Definition 3.9 and Theorem 3.10.
#print axioms internalCharacter
#print axioms character_comp
#print axioms transfer_unit_general
#print axioms characterEnd
#print axioms characterEnd_apply
#print axioms characterEnd_tensor

-- Section 4. Additivity, Theorem 4.1 and Corollaries 4.2–4.3.
#print axioms closeStrand_shortExact
#print axioms transfer_shortExact
#print axioms actionCoordinates
#print axioms actionCoordinates_head
#print axioms exists_action
#print axioms character_probe
#print axioms internalCharacter_linearIndependent
#print axioms characterRingHom
#print axioms characterMap
#print axioms characterMap_of
#print axioms classFunctionMap
#print axioms classFunctionMap_basis
#print axioms classFunctionMap_injective
#print axioms characterMap_injective
#print axioms finrank_classFunctions

-- Section 5. Cointegrals, the twisted Fourier transform and Theorem 5.9.
#print axioms TensorFunctor.doubleRight_distinguished
#print axioms TensorFunctor.exists_relative_counit
#print axioms center_unimodular
#print axioms exists_cointegral
#print axioms perfect_induced
#print axioms exists_perfect_classFunction
#print axioms twistedFourier
#print axioms character_mul_zero
#print axioms separates_of_surjective
#print axioms radical_coordinate_zero
#print axioms semisimple_of_separates
#print axioms character_dimension_iff
#print axioms classFunctionMap_bijective_iff

-- Theorems 6.5 and 6.6 in arbitrary characteristic.
#print axioms IsFiniteSemisimple.end_jacobson
#print axioms IsFiniteSemisimple.end_semisimple
#print axioms IsFiniteSemisimple.simple_map_retract
#print axioms IsFiniteSemisimple.commutative_iff
#print axioms CatLib.FusionCenter.CharacterTable.basis_mul
#print axioms CatLib.FusionCenter.CharacterTable.regular
#print axioms CatLib.FusionCenter.CharacterTable.basis_mul_regular
#print axioms CatLib.FusionCenter.CharacterTable.regular_ne_zero
#print axioms CatLib.FusionCenter.CharacterTable.regular_square
#print axioms CatLib.FusionCenter.CharacterTable.nonzero
#print axioms CatLib.FusionCenter.CharacterTable.equivalence
#print axioms CatLib.FusionCenter.CharacterTable.equivalence_basis
#print axioms CatLib.FusionCenter.CharacterTable.semisimple
#print axioms CatLib.FusionCenter.CharacterTable.multiplicity_free

-- Central action, Fourier inversion and the correction to equation (6.10).
#print axioms CatLib.FusionCenter.CharacterTable.pairing
#print axioms CatLib.FusionCenter.CharacterTable.pair_character
#print axioms CatLib.FusionCenter.CharacterTable.values_action
#print axioms CatLib.FusionCenter.CharacterTable.values_bijective
#print axioms CatLib.FusionCenter.CharacterTable.elements
#print axioms CatLib.FusionCenter.CharacterTable.elements_action
#print axioms CatLib.FusionCenter.CharacterTable.elements_pair
#print axioms CatLib.FusionCenter.CharacterTable.left_character
#print axioms CatLib.FusionCenter.CharacterTable.elements_mul
#print axioms CatLib.FusionCenter.CharacterTable.functions
#print axioms CatLib.FusionCenter.CharacterTable.functions_basis
#print axioms CatLib.FusionCenter.CharacterTable.dual_dim
#print axioms CatLib.FusionCenter.CharacterTable.normalized
#print axioms CatLib.FusionCenter.CharacterTable.antipode
#print axioms CatLib.FusionCenter.CharacterTable.transform
#print axioms CatLib.FusionCenter.CharacterTable.transform_elements
#print axioms CatLib.FusionCenter.CharacterTable.transform_projector
#print axioms CatLib.FusionCenter.CharacterTable.transform_inverse
#print axioms CatLib.FusionCenter.CharacterTable.inverse_transform
#print axioms CatLib.FusionCenter.CharacterTable.fourier
#print axioms CatLib.FusionCenter.CharacterTable.inverse_character
#print axioms CatLib.FusionCenter.CharacterTable.printed_iff
#print axioms CatLib.FusionCenter.CharacterTable.Graded.grading
#print axioms CatLib.FusionCenter.CharacterTable.Graded.pivot
#print axioms CatLib.FusionCenter.CharacterTable.Graded.dimension
#print axioms CatLib.FusionCenter.CharacterTable.Graded.commutative
#print axioms CatLib.FusionCenter.CharacterTable.Graded.unequal
#print axioms CatLib.FusionCenter.CharacterTable.Graded.counterexample

-- Definitions 6.7 and 6.8, Theorem 6.9, Lemma 6.10, Corollary 6.11 and Theorem 6.12.
#print axioms CatLib.FusionCenter.CharacterTable.Conjugacy
#print axioms CatLib.FusionCenter.CharacterTable.size
#print axioms CatLib.FusionCenter.CharacterTable.size_ne
#print axioms CatLib.FusionCenter.CharacterTable.split
#print axioms CatLib.FusionCenter.CharacterTable.block
#print axioms CatLib.FusionCenter.CharacterTable.component
#print axioms CatLib.FusionCenter.CharacterTable.indicator
#print axioms CatLib.FusionCenter.CharacterTable.indicator_eq
#print axioms CatLib.FusionCenter.CharacterTable.classSum
#print axioms CatLib.FusionCenter.CharacterTable.average
#print axioms CatLib.FusionCenter.CharacterTable.entry
#print axioms CatLib.FusionCenter.CharacterTable.entry_eq
#print axioms CatLib.FusionCenter.CharacterTable.coeff_eq
#print axioms CatLib.FusionCenter.CharacterTable.expansion
#print axioms CatLib.FusionCenter.CharacterTable.compare_character
#print axioms CatLib.FusionCenter.CharacterTable.trace_basis
#print axioms CatLib.FusionCenter.CharacterTable.trace_eq
#print axioms CatLib.FusionCenter.CharacterTable.trace_block
#print axioms CatLib.FusionCenter.CharacterTable.coeff_unit
#print axioms CatLib.FusionCenter.CharacterTable.basis_unit
#print axioms CatLib.FusionCenter.CharacterTable.unit_product
#print axioms CatLib.FusionCenter.CharacterTable.vacuum
#print axioms CatLib.FusionCenter.CharacterTable.component_ne
#print axioms CatLib.FusionCenter.CharacterTable.evaluation
#print axioms CatLib.FusionCenter.CharacterTable.evaluate_mul
#print axioms CatLib.FusionCenter.CharacterTable.evaluate_basis
#print axioms CatLib.FusionCenter.CharacterTable.first_row
#print axioms CatLib.FusionCenter.CharacterTable.block_action
#print axioms CatLib.FusionCenter.CharacterTable.component_mul
#print axioms CatLib.FusionCenter.CharacterTable.finite
#print axioms CatLib.FusionCenter.CharacterTable.complete
#print axioms CatLib.FusionCenter.CharacterTable.decompose
#print axioms CatLib.FusionCenter.CharacterTable.character_formula
#print axioms CatLib.FusionCenter.CharacterTable.row_relation
#print axioms CatLib.FusionCenter.CharacterTable.evaluate_component
#print axioms CatLib.FusionCenter.CharacterTable.column_relation
#print axioms CatLib.FusionCenter.CharacterTable.columns
#print axioms CatLib.FusionCenter.CharacterTable.count
#print axioms CatLib.FusionCenter.CharacterTable.cyclotomic

-- Categorical integrals, the symmetric Frobenius trace and dual conjugation in §6.1.
#print axioms CatLib.FusionCenter.CharacterTable.tau
#print axioms CatLib.FusionCenter.CharacterTable.tau_object
#print axioms CatLib.FusionCenter.CharacterTable.symmetric
#print axioms CatLib.FusionCenter.CharacterTable.theta
#print axioms CatLib.FusionCenter.CharacterTable.tau_theta
#print axioms CatLib.FusionCenter.CharacterTable.theta_left
#print axioms CatLib.FusionCenter.CharacterTable.theta_right
#print axioms CatLib.FusionCenter.CharacterTable.eigen_iff
#print axioms CatLib.FusionCenter.CharacterTable.dimension
#print axioms CatLib.FusionCenter.CharacterTable.dimension_basis
#print axioms CatLib.FusionCenter.CharacterTable.unit_action
#print axioms CatLib.FusionCenter.CharacterTable.dimension_pair
#print axioms CatLib.FusionCenter.CharacterTable.cointegral_mul
#print axioms CatLib.FusionCenter.CharacterTable.dualRegular
#print axioms CatLib.FusionCenter.CharacterTable.dualRegular_ne
#print axioms CatLib.FusionCenter.CharacterTable.dualRegular_expansion
#print axioms CatLib.FusionCenter.CharacterTable.dualRegular_cointegral
#print axioms CatLib.FusionCenter.CharacterTable.cointegral_test
#print axioms CatLib.FusionCenter.CharacterTable.normalized_eq
#print axioms CatLib.FusionCenter.CharacterTable.normalized_cointegral
#print axioms CatLib.FusionCenter.CharacterTable.volume
#print axioms CatLib.FusionCenter.CharacterTable.normalized_unit
#print axioms CatLib.FusionCenter.CharacterTable.counit_element
#print axioms CatLib.FusionCenter.CharacterTable.projector_counit
#print axioms CatLib.FusionCenter.CharacterTable.right_supported
#print axioms CatLib.FusionCenter.CharacterTable.integral
#print axioms CatLib.FusionCenter.CharacterTable.simple_action
#print axioms CatLib.FusionCenter.CharacterTable.antipode_action
#print axioms CatLib.FusionCenter.CharacterTable.antipode_projector
#print axioms CatLib.FusionCenter.CharacterTable.antipode_involutive
#print axioms CatLib.FusionCenter.CharacterTable.normalized_unique

-- Section 5, the Frobenius pairing, contraction against the counit and trace formula.
#print axioms CatLib.Contraction.first_eval
#print axioms CatLib.Contraction.second_eval
#print axioms CatLib.Contraction.closure_independent
#print axioms CatLib.FusionCenter.Integrals.central_perfect
#print axioms CatLib.FusionCenter.Integrals.frobeniusPairing
#print axioms CatLib.FusionCenter.Integrals.evaluation_eq
#print axioms CatLib.FusionCenter.Integrals.cup_eq
#print axioms CatLib.FusionCenter.Integrals.cap_eq
#print axioms CatLib.FusionCenter.Integrals.perfect
#print axioms CatLib.FusionCenter.Integrals.canonicalIntegral
#print axioms CatLib.FusionCenter.Integrals.canonical_spec
#print axioms CatLib.FusionCenter.Integrals.canonical_unique
#print axioms CatLib.FusionCenter.Integrals.cup_product
#print axioms CatLib.FusionCenter.Integrals.drinfeldTrace
#print axioms CatLib.FusionCenter.Integrals.closure_eq
#print axioms CatLib.FusionCenter.Integrals.trace_formula
#print axioms CatLib.FusionCenter.Integrals.class_trace

-- Theorem 5.1 and Propositions 5.2 and 5.6.
#print axioms CatLib.Semisimple.identityRing
#print axioms CatLib.Semisimple.identity_semisimple
#print axioms CatLib.Semisimple.square_zero_identity
#print axioms CatLib.FusionCenter.Integrals.unimodular
#print axioms CatLib.FusionCenter.Integrals.trivial_iff
#print axioms CatLib.FusionCenter.Integrals.naturalAction
#print axioms CatLib.FusionCenter.Integrals.naturalAction_app
#print axioms CatLib.FusionCenter.Integrals.naturalAction_mul
#print axioms CatLib.FusionCenter.Integrals.square_of_zero
#print axioms CatLib.FusionCenter.Integrals.semisimple_iff

-- The Fourier transform, equations (5.14)–(5.17), and comparison with the fusion case.
#print axioms CatLib.FusionCenter.Integrals.pull_mate
#print axioms CatLib.FusionCenter.Integrals.pull_injective
#print axioms CatLib.FusionCenter.Integrals.antipodal
#print axioms CatLib.FusionCenter.Integrals.antipodal_action
#print axioms CatLib.FusionCenter.Integrals.fourierTransform
#print axioms CatLib.FusionCenter.Integrals.twisted_inverse
#print axioms CatLib.FusionCenter.Integrals.fourier_inverse
#print axioms CatLib.FusionCenter.CharacterTable.antipode_eq
#print axioms CatLib.FusionCenter.CharacterTable.fourier_eq

-- Theorem 4.11. Composition factors of the coend of any left exact linear functor.
#print axioms DeligneTensorProduct.exists_homKernel
#print axioms DeligneTensorProduct.HomKernel.entriesColimit
#print axioms SimpleProjectiveCovers.class_apply
#print axioms DeligneTensorProduct.HomKernel.class_apply
#print axioms DeligneTensorProduct.HomKernel.class_sum
#print axioms CoendFactors.pairing
#print axioms CoendFactors.diagram
#print axioms CoendFactors.represented
#print axioms CoendFactors.exists_coend
#print axioms CoendFactors.factors
