/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 16:02:27 +08:00
-/
module

public import CatLib.FusionCategory.Characters.Semisimplicity
public import CatLib.FusionCategory.Characters.Conjugacy.Maschke
public import CatLib.FusionCategory.Characters.Conjugacy.FourierExample
public import CatLib.FusionCategory.Characters.Conjugacy.Cyclotomic
public import CatLib.FusionCategory.Characters.Conjugacy.Antipode
public import CatLib.FusionCategory.Characters.Fourier.Trace
public import CatLib.FusionCategory.Characters.Fourier.Unimodular
public import CatLib.FusionCategory.Characters.Fourier.Duality
public import CatLib.TensorCategory.CoendFactors

/-! # The monoidal center and the character algebra

Kenichi Shimizu, [arXiv:1504.01178v3](https://arxiv.org/abs/1504.01178v3).
-/

open CatLib FusionCenter

-- Sections 3.1–3.4. The adjoint algebra, action and convolution.
#check CentralEnd.finiteAdjunction
#check CentralEnd.inductionHomEquiv
#check inductionHomEquiv_app
#check TensorFunctor.inducedUnitAlgebra
#check inducedUnit_mul_counit
#check adjointAction
#check inductionHomEquiv_action
#check adjointAction_mul
#check classFunctionEquiv
#check classFunctionEquiv_apply
#check classFunctionEquiv_mul

-- Section 3.5. Definition 3.9 and Theorem 3.10.
#check internalCharacter
#check character_comp
#check transfer_unit_general
#check characterEnd
#check characterEnd_apply
#check characterEnd_tensor

-- Section 4. Additivity, Theorem 4.1 and Corollaries 4.2–4.3.
#check closeStrand_shortExact
#check transfer_shortExact
#check actionCoordinates
#check actionCoordinates_head
#check exists_action
#check character_probe
#check internalCharacter_linearIndependent
#check characterRingHom
#check characterMap
#check characterMap_of
#check classFunctionMap
#check classFunctionMap_basis
#check classFunctionMap_injective
#check characterMap_injective
#check finrank_classFunctions

-- Section 5. Cointegrals, the twisted Fourier transform and Theorem 5.9.
#check TensorFunctor.doubleRight_distinguished
#check TensorFunctor.exists_relative_counit
#check center_unimodular
#check exists_cointegral
#check perfect_induced
#check exists_perfect_classFunction
#check twistedFourier
#check character_mul_zero
#check separates_of_surjective
#check radical_coordinate_zero
#check semisimple_of_separates
#check character_dimension_iff
#check classFunctionMap_bijective_iff

-- Theorems 6.5 and 6.6 in arbitrary characteristic.
#check IsFiniteSemisimple.end_jacobson
#check IsFiniteSemisimple.end_semisimple
#check IsFiniteSemisimple.simple_map_retract
#check IsFiniteSemisimple.commutative_iff
#check CatLib.FusionCenter.CharacterTable.basis_mul
#check CatLib.FusionCenter.CharacterTable.regular
#check CatLib.FusionCenter.CharacterTable.basis_mul_regular
#check CatLib.FusionCenter.CharacterTable.regular_ne_zero
#check CatLib.FusionCenter.CharacterTable.regular_square
#check CatLib.FusionCenter.CharacterTable.nonzero
#check CatLib.FusionCenter.CharacterTable.equivalence
#check CatLib.FusionCenter.CharacterTable.equivalence_basis
#check CatLib.FusionCenter.CharacterTable.semisimple
#check CatLib.FusionCenter.CharacterTable.multiplicity_free

-- Central action, Fourier inversion and the correction to equation (6.10).
#check CatLib.FusionCenter.CharacterTable.pairing
#check CatLib.FusionCenter.CharacterTable.pair_character
#check CatLib.FusionCenter.CharacterTable.values_action
#check CatLib.FusionCenter.CharacterTable.values_bijective
#check CatLib.FusionCenter.CharacterTable.elements
#check CatLib.FusionCenter.CharacterTable.elements_action
#check CatLib.FusionCenter.CharacterTable.elements_pair
#check CatLib.FusionCenter.CharacterTable.left_character
#check CatLib.FusionCenter.CharacterTable.elements_mul
#check CatLib.FusionCenter.CharacterTable.functions
#check CatLib.FusionCenter.CharacterTable.functions_basis
#check CatLib.FusionCenter.CharacterTable.dual_dim
#check CatLib.FusionCenter.CharacterTable.normalized
#check CatLib.FusionCenter.CharacterTable.antipode
#check CatLib.FusionCenter.CharacterTable.transform
#check CatLib.FusionCenter.CharacterTable.transform_elements
#check CatLib.FusionCenter.CharacterTable.transform_projector
#check CatLib.FusionCenter.CharacterTable.transform_inverse
#check CatLib.FusionCenter.CharacterTable.inverse_transform
#check CatLib.FusionCenter.CharacterTable.fourier
#check CatLib.FusionCenter.CharacterTable.inverse_character
#check CatLib.FusionCenter.CharacterTable.printed_iff
#check CatLib.FusionCenter.CharacterTable.Graded.grading
#check CatLib.FusionCenter.CharacterTable.Graded.pivot
#check CatLib.FusionCenter.CharacterTable.Graded.dimension
#check CatLib.FusionCenter.CharacterTable.Graded.commutative
#check CatLib.FusionCenter.CharacterTable.Graded.unequal
#check CatLib.FusionCenter.CharacterTable.Graded.counterexample

-- Definitions 6.7 and 6.8, Theorem 6.9, Lemma 6.10, Corollary 6.11 and Theorem 6.12.
#check CatLib.FusionCenter.CharacterTable.Conjugacy
#check CatLib.FusionCenter.CharacterTable.size
#check CatLib.FusionCenter.CharacterTable.size_ne
#check CatLib.FusionCenter.CharacterTable.split
#check CatLib.FusionCenter.CharacterTable.block
#check CatLib.FusionCenter.CharacterTable.component
#check CatLib.FusionCenter.CharacterTable.indicator
#check CatLib.FusionCenter.CharacterTable.indicator_eq
#check CatLib.FusionCenter.CharacterTable.classSum
#check CatLib.FusionCenter.CharacterTable.average
#check CatLib.FusionCenter.CharacterTable.entry
#check CatLib.FusionCenter.CharacterTable.entry_eq
#check CatLib.FusionCenter.CharacterTable.coeff_eq
#check CatLib.FusionCenter.CharacterTable.expansion
#check CatLib.FusionCenter.CharacterTable.compare_character
#check CatLib.FusionCenter.CharacterTable.trace_basis
#check CatLib.FusionCenter.CharacterTable.trace_eq
#check CatLib.FusionCenter.CharacterTable.trace_block
#check CatLib.FusionCenter.CharacterTable.coeff_unit
#check CatLib.FusionCenter.CharacterTable.basis_unit
#check CatLib.FusionCenter.CharacterTable.unit_product
#check CatLib.FusionCenter.CharacterTable.vacuum
#check CatLib.FusionCenter.CharacterTable.component_ne
#check CatLib.FusionCenter.CharacterTable.evaluation
#check CatLib.FusionCenter.CharacterTable.evaluate_mul
#check CatLib.FusionCenter.CharacterTable.evaluate_basis
#check CatLib.FusionCenter.CharacterTable.first_row
#check CatLib.FusionCenter.CharacterTable.block_action
#check CatLib.FusionCenter.CharacterTable.component_mul
#check CatLib.FusionCenter.CharacterTable.finite
#check CatLib.FusionCenter.CharacterTable.complete
#check CatLib.FusionCenter.CharacterTable.decompose
#check CatLib.FusionCenter.CharacterTable.character_formula
#check CatLib.FusionCenter.CharacterTable.row_relation
#check CatLib.FusionCenter.CharacterTable.evaluate_component
#check CatLib.FusionCenter.CharacterTable.column_relation
#check CatLib.FusionCenter.CharacterTable.columns
#check CatLib.FusionCenter.CharacterTable.count
#check CatLib.FusionCenter.CharacterTable.cyclotomic

-- Categorical integrals, the symmetric Frobenius trace and dual conjugation in §6.1.
#check CatLib.FusionCenter.CharacterTable.tau
#check CatLib.FusionCenter.CharacterTable.tau_object
#check CatLib.FusionCenter.CharacterTable.symmetric
#check CatLib.FusionCenter.CharacterTable.theta
#check CatLib.FusionCenter.CharacterTable.tau_theta
#check CatLib.FusionCenter.CharacterTable.theta_left
#check CatLib.FusionCenter.CharacterTable.theta_right
#check CatLib.FusionCenter.CharacterTable.eigen_iff
#check CatLib.FusionCenter.CharacterTable.dimension
#check CatLib.FusionCenter.CharacterTable.dimension_basis
#check CatLib.FusionCenter.CharacterTable.unit_action
#check CatLib.FusionCenter.CharacterTable.dimension_pair
#check CatLib.FusionCenter.CharacterTable.cointegral_mul
#check CatLib.FusionCenter.CharacterTable.dualRegular
#check CatLib.FusionCenter.CharacterTable.dualRegular_ne
#check CatLib.FusionCenter.CharacterTable.dualRegular_expansion
#check CatLib.FusionCenter.CharacterTable.dualRegular_cointegral
#check CatLib.FusionCenter.CharacterTable.cointegral_test
#check CatLib.FusionCenter.CharacterTable.normalized_eq
#check CatLib.FusionCenter.CharacterTable.normalized_cointegral
#check CatLib.FusionCenter.CharacterTable.volume
#check CatLib.FusionCenter.CharacterTable.normalized_unit
#check CatLib.FusionCenter.CharacterTable.counit_element
#check CatLib.FusionCenter.CharacterTable.projector_counit
#check CatLib.FusionCenter.CharacterTable.right_supported
#check CatLib.FusionCenter.CharacterTable.integral
#check CatLib.FusionCenter.CharacterTable.simple_action
#check CatLib.FusionCenter.CharacterTable.antipode_action
#check CatLib.FusionCenter.CharacterTable.antipode_projector
#check CatLib.FusionCenter.CharacterTable.antipode_involutive
#check CatLib.FusionCenter.CharacterTable.normalized_unique

-- Section 5, the Frobenius pairing, contraction against the counit and trace formula.
#check CatLib.Contraction.first_eval
#check CatLib.Contraction.second_eval
#check CatLib.Contraction.closure_independent
#check CatLib.FusionCenter.Integrals.central_perfect
#check CatLib.FusionCenter.Integrals.frobeniusPairing
#check CatLib.FusionCenter.Integrals.evaluation_eq
#check CatLib.FusionCenter.Integrals.cup_eq
#check CatLib.FusionCenter.Integrals.cap_eq
#check CatLib.FusionCenter.Integrals.perfect
#check CatLib.FusionCenter.Integrals.canonicalIntegral
#check CatLib.FusionCenter.Integrals.canonical_spec
#check CatLib.FusionCenter.Integrals.canonical_unique
#check CatLib.FusionCenter.Integrals.cup_product
#check CatLib.FusionCenter.Integrals.drinfeldTrace
#check CatLib.FusionCenter.Integrals.closure_eq
#check CatLib.FusionCenter.Integrals.trace_formula
#check CatLib.FusionCenter.Integrals.class_trace

-- Theorem 5.1 and Propositions 5.2 and 5.6.
#check CatLib.Semisimple.identityRing
#check CatLib.Semisimple.identity_semisimple
#check CatLib.Semisimple.square_zero_identity
#check CatLib.FusionCenter.Integrals.unimodular
#check CatLib.FusionCenter.Integrals.trivial_iff
#check CatLib.FusionCenter.Integrals.naturalAction
#check CatLib.FusionCenter.Integrals.naturalAction_app
#check CatLib.FusionCenter.Integrals.naturalAction_mul
#check CatLib.FusionCenter.Integrals.square_of_zero
#check CatLib.FusionCenter.Integrals.semisimple_iff

-- The Fourier transform, equations (5.14)–(5.17), and comparison with the fusion case.
#check CatLib.FusionCenter.Integrals.pull_mate
#check CatLib.FusionCenter.Integrals.pull_injective
#check CatLib.FusionCenter.Integrals.antipodal
#check CatLib.FusionCenter.Integrals.antipodal_action
#check CatLib.FusionCenter.Integrals.fourierTransform
#check CatLib.FusionCenter.Integrals.twisted_inverse
#check CatLib.FusionCenter.Integrals.fourier_inverse
#check CatLib.FusionCenter.CharacterTable.antipode_eq
#check CatLib.FusionCenter.CharacterTable.fourier_eq

-- Theorem 4.11. Composition factors of the coend of any left exact linear functor.
#check DeligneTensorProduct.exists_homKernel
#check DeligneTensorProduct.HomKernel.entriesColimit
#check SimpleProjectiveCovers.class_apply
#check DeligneTensorProduct.HomKernel.class_apply
#check DeligneTensorProduct.HomKernel.class_sum
#check CoendFactors.pairing
#check CoendFactors.diagram
#check CoendFactors.represented
#check CoendFactors.exists_coend
#check CoendFactors.factors
