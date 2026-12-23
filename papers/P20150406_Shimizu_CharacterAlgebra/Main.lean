/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 16:02:27 +08:00
-/
module

public import CatLib.FusionCategory.Characters.Semisimplicity
public import CatLib.FusionCategory.Characters.Conjugacy.Maschke
public import CatLib.FusionCategory.Characters.Conjugacy.FourierExample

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
#check IsFiniteSemisimple.simple_retraction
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
