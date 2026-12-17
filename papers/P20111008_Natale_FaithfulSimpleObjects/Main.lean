/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 20:14:44 +08:00
-/
module

public import CatLib.FusionCategory.Grading.TensorOrder
public import CatLib.FusionCategory.Grading.TambaraYamagamiClassification
public import CatLib.FusionCategory.Grading.TambaraYamagamiModularization

/-! # Faithful simple objects, orders and gradings of fusion categories

Sonia Natale, [arXiv:1110.1686v1](https://arxiv.org/abs/1110.1686v1).
See [proof coverage](README.md) for the scope and the positive-order convention.
-/

open CatLib

-- Theorem 2.1. Commutator closure and descent along the upper central series.
#check BasedRingData.mem_commutatorSupport_iff
#check BasedRingData.eq_univ_of_meets_degrees
#check IsTensorSubcategory.eq_top_of_meets_degrees
#check tensorGenerates_iff_degrees

-- Section 3. Faithfulness means generation as a tensor subcategory.
#check IsTensorGenerator
#check isTensorGenerator_iff_singleton
#check simpleTensorOrder_spec

-- Theorem 4.1. Orders, arbitrary generating families, and the singleton case.
#check FusionGrading.orderOf_dvd_of_unit_map
#check FusionGrading.degree_order_dvd
#check TensorGenerates.closure_degrees
#check IsTensorGenerator.zpowers_degree
#check IsTensorGenerator.universalCard_dvd
#check IsTensorGenerator.card_of_selfDual

-- Corollary 4.4(i), Theorem 4.7 and Proposition 4.8.
#check universalExponent_dvd
#check isTensorGenerator_iff_zpowers_degree
#check exists_simple_tensorGenerator_iff_isCyclic
#check TensorGenerates.exponent_dvd_lcm
#check TensorGenerates.exponent_dvd_two

-- Section 5. Generalized Tambara–Yamagami rules and the common stabilizer.
open HasGeneralizedTambaraYamagamiRules
#check HasGeneralizedTambaraYamagamiRules
#check upperCentral_two
#check transitive_left
#check transitive_right
#check fpDim_eq
#check fpDim_sq_eq_stabilizer_card

-- Proposition 5.3. Neutral simples, group order and the rank-one components.
#check adjoint_eq_stabilizer
#check universalCard_mul_stabilizer_card
#check eq_of_degree_eq

-- Lemma 5.4(i). Order two and, over the complex numbers, a fermion.
#check neutral_pair
#check fpDim_sq_two
#check exists_neutral_fermion

-- Theorem 5.5. Pointed and Ising factors.
#check IsFermion.exists_pointed_complement
#check ClosedSimpleClasses.pointed_iff_le_invertibles
#check exists_pointed_factor
#check ribbon_splitting
#check FusionGrading.isingEquivalence_of_four_nonpointed
#check generalizedTambaraYamagami_of_fpDim_sq_two
#check of_product
#check iff_pointed_ising

-- Theorem 6.5. Dominant braided images in a nondegenerate target.
#check TensorConstituents.surjective_of_dominant
#check of_dominant
#check invertible_iff_of_occurs
#check integral_iff_of_dominant
#check integral_iff_pointed
#check HasTambaraYamagamiRules.adjoint_eq_pointed
#check HasTambaraYamagamiRules.pointed_image_symmetric
#check HasTambaraYamagamiRules.ising_of_not_integral
#check FusionGrading.braidedIsing_of_four_nonpointed
