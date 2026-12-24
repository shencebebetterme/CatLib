/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.FusionCategory.Obstruction.HigherSchur
public import CatLib.FusionCategory.Obstruction.MatrixSchur
public import CatLib.FusionRing.Analysis.BasedBounds
public import CatLib.FusionRing.Analysis.SmallMoments
public import CatLib.FusionCategory.Isaacs.DualProduct
public import CatLib.FusionCategory.Isaacs.Ribbon
public import CatLib.FusionCategory.Isaacs.Modular
public import CatLib.FusionCategory.Isaacs.Ordinary

/-! # On a necessary condition for unitary categorification of fusion rings

Pavel Etingof, Dmitri Nikshych and Victor Ostrik (2021). [Source](https://arxiv.org/abs/2102.13239v2)

Prove the unitary matrix inequalities, spherical tensor formulas and Isaacs criteria, including the finite-group and modular cases.

[Paper 37 · scope and proofs](../../docs/papers/Fusion.md#p37)
-/

open CatLib

-- Proposition 2.1.
#check BasedRingData.coeff_square_sum
#check BasedRingData.coeff_le_ratio
#check BasedRingData.coeff_rpow
#check BasedRingData.coeff_le_min
#check BasedRingData.coeff_overlap

-- Lemma 3.1, Theorem 3.2 and Corollary 3.3.
#check Codegree.matrix_orthogonality
#check Codegree.matrix_orthogonality_ne
#check Codegree.formal_positive
#check InducedUnit.representationCodegree_positive
#check InducedUnit.representation_orthogonality
#check FusionCenter.coefficient_trace
#check FusionCenter.central_dimension_positive
#check FusionCenter.coefficient_orthogonality
#check SphericalCharacter.mass_eq

-- Theorem 4.1 in both inner-product conventions, and Example 4.2.
#check Categorification.unitary_matrix_moment_nonneg
#check Categorification.unitary_column_moment_nonneg
#check Categorification.unitary_character_moment_nonneg
#check no_unitary_of_matrix_moment
#check Categorification.normalized_character_moment_nonneg
#check BasedRingData.unary_moment_nonneg
#check BasedRingData.binary_moment_nonneg
#check BasedRingData.binary_moment_zero
#check BasedRingData.binary_moment_norm

-- Proposition 4.3 and Corollaries 4.4, 4.5.
#check FusionCenter.projectVector
#check FusionCenter.projectFunctional
#check FusionCenter.coefficient_tensor
#check FusionCenter.sphericalAverage_eq
#check FusionCenter.centralVectors
#check FusionCenter.centralFunctionals
#check FusionCenter.spherical_moment
#check FusionCenter.momentOperator_pair
#check FusionCenter.spherical_operator
#check trace_piTensor
#check FusionCenter.spherical_character_moment
#check SphericalCharacter.normalized
#check SphericalCharacter.invariant_pairing

-- Remark 4.6 in the commutative case.
#check SphericalCharacter.row_pivotal
#check SphericalCharacter.rowForm_invariant
#check SphericalCharacter.rowForm_nondegenerate
#check SphericalCharacter.rowBasis
#check SphericalCharacter.character_product
#check SphericalCharacter.character_recursion

-- Section 5.1, including Propositions 5.2 and 5.4.
#check SphericalCharacter.classDim_integral
#check SphericalCharacter.column
#check SphericalCharacter.IsIsaacsAt.mono
#check SphericalCharacter.value_central
#check SphericalCharacter.braided_isaacs
#check SphericalCharacter.ribbon_isaacs
#check SphericalCharacter.IsFrobeniusAt.mono
#check SphericalCharacter.IsFrobeniusAt.isaacs
#check SphericalCharacter.frobenius_square
#check SphericalCharacter.IsIsaacsAt.frobenius
#check SphericalCharacter.IsIsaacsAt.frobenius_one

-- Theorem 5.5 and Definition 5.6.
#check integral_of_scaled_powers
#check SphericalCharacter.joint_quotient
#check SphericalCharacter.isaacs_of_repeated
#check SphericalCharacter.isaacs_iff_integral_joint
#check SphericalCharacter.IsStronglyIsaacs.isaacs

-- Theorem 5.7 and equation (5.1).
#check FiniteGroupRepresentations.evaluation_surjective
#check FiniteGroupRepresentations.completion_formula
#check SphericalCharacter.group_classDim
#check SphericalCharacter.group_pivot
#check SphericalCharacter.group_joint
#check SphericalCharacter.group_joint_ordinary
#check SphericalCharacter.group_joint_fixed
#check SphericalCharacter.group_strong
#check SphericalCharacter.group_ordinary_formula
#check SphericalCharacter.modular_classDim
#check SphericalCharacter.modular_invariant
#check SphericalCharacter.modular_joint
#check SphericalCharacter.modular_strong
