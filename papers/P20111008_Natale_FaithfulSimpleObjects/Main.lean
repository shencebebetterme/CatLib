/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 20:14:44 +08:00
-/
module

public import CatLib.FusionCategory.Grading.TensorOrder
public import CatLib.FusionCategory.Grading.TambaraYamagamiClassification
public import CatLib.FusionCategory.Grading.TambaraYamagamiModularization
public import CatLib.FusionCategory.Grading.TambaraYamagamiOrder
public import CatLib.FusionCategory.Grading.TambaraYamagamiQuotient
public import CatLib.FusionCategory.Grading.TambaraYamagamiParity
public import CatLib.FusionCategory.Dimension.IntegralSimpleRibbon
public import CatLib.FusionCategory.Grading.NilpotentOrder
public import CatLib.FusionCategory.Deligne.Generators
public import CatLib.FusionCategory.Grading.InvertibleGenerators
public import CatLib.HopfAlgebra.FiniteModuleRep.LeftKernel.FaithfulCenter
public import CatLib.HopfAlgebra.FiniteModuleRep.RightKernel.Center
public import CatLib.HopfAlgebra.FiniteModuleRep.RightKernel.Intersection
public import CatLib.FusionCategory.Grading.FirstOccurrence
public import CatLib.FusionCategory.Grading.RotationBound
public import CatLib.HopfAlgebra.Skew.OrbitFailure
public import CatLib.HopfAlgebra.FiniteModuleRep.RightKernel.Generator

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

-- Lemma 5.4(ii). The spin object has tensor order two.
#check simpleTensorOrder_two_of_square
#check FusionGrading.unit_in_square_of_four_nonpointed
#check HasGeneralizedTambaraYamagamiRules.exists_order_two

-- Lemmas 6.1 and 6.4, Proposition 6.3 and Theorem 6.5 with existence.
#check RightModules.free_centralizes_iff
#check Deequivariantization.kernel_iff_transparent
#check Deequivariantization.dominant_free
#check Deequivariantization.nondegenerate_modules
#check Deequivariantization.quotientBraided
#check GaloisAlgebra.braided_twists
#check GaloisAlgebra.comparisonBraided
#check Deequivariantization.Recovered
#check Deequivariantization.recovered
#check Deequivariantization.full_representation
#check Deequivariantization.modularize
#check FusionImage.reflect_simple
#check FiniteGroupRepresentations.line_dimension
#check FiniteGroupRepresentations.lineCharacter
#check FiniteGroupRepresentations.line_injective
#check FiniteGroupRepresentations.pointed_dual
#check HasTambaraYamagamiRules.near_integral
#check HasTambaraYamagamiRules.tannakian_center
#check HasTambaraYamagamiRules.transparent_iff_self_braiding
#check HasTambaraYamagamiRules.pointed_dimension
#check HasTambaraYamagamiRules.unit_kernel
#check HasTambaraYamagamiRules.unit_surjective
#check HasTambaraYamagamiRules.card_target_units
#check HasTambaraYamagamiRules.quotient_units
#check HasTambaraYamagamiRules.target_units
#check HasTambaraYamagamiRules.acting_group
#check HasTambaraYamagamiRules.kernel_labels
#check HasTambaraYamagamiRules.center_dimension_of_alternating
#check HasTambaraYamagamiRules.exists_modularization

-- Remark 6.2 and the parity criterion following Theorem 6.5.
#check HasTambaraYamagamiRules.nontrivial_self_braiding
#check HasTambaraYamagamiRules.exceptional_sq
#check HasTambaraYamagamiRules.integral_iff_square
#check HasTambaraYamagamiRules.integral_iff_even_rank

-- Natale 5.4–5.5 and 6.1–6.5 over an algebraically closed field of characteristic zero.
#check CatLib.IsWeaklyIntegralFusion.ribbon_integral_simples
#check CatLib.RibbonStructure.self_braiding_of_dimension_one
#check CatLib.centralizes_of_twist_one_of_fixes_over
#check CatLib.HasGeneralizedTambaraYamagamiRules.neutral_fermion_of_ribbon
#check CatLib.HasGeneralizedTambaraYamagamiRules.exists_neutral_fermion_over
#check CatLib.HasGeneralizedTambaraYamagamiRules.complement_of_neutral_fermion
#check CatLib.HasGeneralizedTambaraYamagamiRules.exists_fermion_complement_over
#check CatLib.HasGeneralizedTambaraYamagamiRules.exists_pointed_factor_over
#check CatLib.HasGeneralizedTambaraYamagamiRules.ribbon_splitting_over
#check CatLib.HasGeneralizedTambaraYamagamiRules.of_product_over
#check CatLib.HasGeneralizedTambaraYamagamiRules.iff_pointed_ising_over
#check CatLib.HasGeneralizedTambaraYamagamiRules.exists_order_two_over
#check CatLib.FusionGrading.braidedIsing_of_four_nonpointed_over
#check CatLib.FusionGrading.unit_in_square_of_four_nonpointed_over
#check CatLib.FiniteGroupRepresentations.pointed_dual_over
#check CatLib.HasTambaraYamagamiRules.near_integral_over
#check CatLib.HasTambaraYamagamiRules.tannakian_center_over
#check CatLib.HasTambaraYamagamiRules.transparent_of_ribbon
#check CatLib.HasTambaraYamagamiRules.transparent_iff_self_braiding_over
#check CatLib.HasTambaraYamagamiRules.center_dimension_of_transparency
#check CatLib.HasTambaraYamagamiRules.modularization_of_transparency
#check CatLib.HasTambaraYamagamiRules.nontrivial_self_braiding_over
#check CatLib.HasTambaraYamagamiRules.exists_modularization_over

-- Corollaries 4.3, 4.4(ii) and Lemma 4.5.
#check simpleTensorOrder_eq_one_iff
#check simpleTensorOrder_two_of_selfDual
#check ClosedSimpleClasses.degree_dvd_return
#check ClosedSimpleClasses.nilpotent_induction
#check ClosedSimpleClasses.unit_of_coprime_return
#check ClosedSimpleClasses.primePower_of_returns
#check IsNilpotentFusion.prime_dvd_of_tensorOrder
#check IsNilpotentFusion.even_of_selfDual
#check IsNilpotentFusion.primePower_of_tensorOrders
#check FusionGrading.tensorOrder_two_of_rank_one

-- Lemma 4.6, both directions for a simple pair.
#check Subgrading.order_dvd_universal
#check PairSupport.full_of_coprime
#check PairLabels.generates_of_coprime
#check PairLabels.coprime_of_generator
#check PairLabels.generates_iff
#check DeligneTensorProduct.simple_pair_generator_iff

-- Corollary 4.9. The character pairing is canonical, while the identification
-- with the group of invertibles uses finite abelian self-duality.
#check FusionGrading.IsUniversal.invertibleCharacterEquiv_spec
#check universal_invertibles
#check IsTensorGenerator.invertibles_cyclic
#check exists_simple_generator_iff_invertibles_cyclic

-- Example 4.2. Faithfulness is tensor generation.
#check FiniteFunctions.characterMap_injective
#check FiniteFunctions.fourierOfPairing
#check FiniteFunctions.fourierOfPairing_apply
#check FiniteFunctions.cyclicFourier
#check HopfImage.quotient_bijective_of_generator
#check HopfImage.cyclic_hopf_center

-- Proposition 3.5. Scalar criterion and the injective action case.
#check IsRightCoidealSubalgebra
#check FiniteModuleRep.rightKernel.mem_iff
#check FiniteModuleRep.rightKernel.le_iff
#check FiniteModuleRep.rightCenter.scalar
#check FiniteModuleRep.rightCenter.trivial_of_scalar
#check FiniteModuleRep.rightCenter.le_iff_scalar
#check FiniteModuleRep.rightCenter.le_iff_character
#check FiniteModuleRep.rightCenter.le_bot_of_injective

-- Preprint Corollary 3.6 and published Corollary 3.4.
#check FiniteModuleRep.GradingCenter.tensor_ext
#check FiniteModuleRep.GradingCenter.action
#check FiniteModuleRep.GradingCenter.homogeneous
#check FiniteModuleRep.GradingCenter.inclusion
#check FiniteModuleRep.GradingCenter.injective
#check FiniteModuleRep.GradingCenter.central
#check FiniteModuleRep.rightCoideal_range
#check FiniteModuleRep.GradingCenter.le_rightCenter
#check FiniteModuleRep.rightKernel.mul_tensor
#check FiniteModuleRep.rightKernel.of_mono
#check FiniteModuleRep.GradingCenter.adjoint
#check FiniteModuleRep.GradingCenter.equal_scalars
#check FiniteModuleRep.GradingCenter.mem_iff
#check FiniteModuleRep.GradingCenter.intersection
#check FiniteModuleRep.GradingCenter.universal_center

-- Definition 3.1, Remarks 3.2–3.3 and Lemma 3.7.
#check PositiveBasis.first_positive_le_card
#check BasedRingData.short_return
#check BasedRingData.powerGenerates_iff_short
#check BasedRingData.powerGenerates_iff_irreducible
#check simpleTensorOrder_eq_two_iff
#check short_tensor_return
#check tensorOrder
#check tensorOrder_spec
#check tensorOrder_eq_simple
#check tensorOrder_le_rank
#check simpleTensorOrder_le_rank
#check isTensorGenerator_iff_short_powers
#check isTensorGenerator_iff_irreducible
#check exists_generator_of_unique_maximal
#check ClosedSimpleClasses.universalInclusion_component
#check exists_universalInclusion_preimage

-- Remark 3.2. The indicator bound.
#check simpleTensorOrder_le_of_rotation
#check rotationExponent
#check simpleTensorOrder_le_rotationExponent
#check rotationExponent_eq
#check simpleTensorOrder_le_exponent

-- Proposition 3.5. Testing categorical faithfulness on a simple orbit module.
#check SkewHopf.hopfAlgebra
#check SkewHopf.Functions.involutive
#check SkewHopf.Functions.semisimple
#check SkewHopf.Functions.orbit_single
#check SkewHopf.Functions.trivial_leftKernel
#check SkewHopf.Functions.generates
#check SkewHopf.Functions.simple
#check SkewHopf.Functions.shift_coideal
#check SkewHopf.Functions.shift_le
#check SkewHopf.Functions.shift_not_central
#check SkewHopf.Functions.OrbitFailure.free
#check SkewHopf.Functions.OrbitFailure.generated
#check SkewHopf.Functions.OrbitFailure.q_mem
#check SkewHopf.Functions.OrbitFailure.noncentral
#check SkewHopf.Functions.OrbitFailure.dimension
#check SkewHopf.Functions.OrbitFailure.counterexample

-- Centrality under either of two additional conditions.
#check adjoint_power_class
#check IsTensorGenerator.adjoint_mem
#check FiniteModuleRep.rightKernel.support_iff
#check FiniteModuleRep.GradingCenter.le_of_normal
#check FiniteModuleRep.GradingCenter.eq_of_normal
#check FiniteModuleRep.GradingCenter.range_le_of_generator
#check FiniteModuleRep.GradingCenter.central_of_normal
#check FiniteModuleRep.GradingCenter.central_of_generator
#check FiniteModuleRep.GradingCenter.range_iff_central
