/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 20:48:34 +08:00
-/
module

public import CatLib.FusionCategory.Grading.GeneratorIndex
public import CatLib.FusionCategory.Grading.CharacterCenter
public import CatLib.FusionRing.Grading.CenterKernel
public import CatLib.FusionCategory.Grading.ModularGenerator
public import CatLib.Models.Fibonacci.AdjointKernel
public import CatLib.Models.FiniteVectorSpaces.Brauer
public import CatLib.HopfAlgebra.FiniteModuleRep.LeftKernel.Coinvariants
public import CatLib.HopfAlgebra.FiniteModuleRep.LeftKernel.CenterIndex
public import CatLib.HopfAlgebra.FiniteModuleRep.LeftKernel.CharacterTest
public import CatLib.HopfAlgebra.FiniteModuleRep.LeftKernel.LabelExhaustion
public import CatLib.FusionCategory.Dimension.RegularInclusion
public import CatLib.HopfAlgebra.FiniteModuleRep.LeftKernel.Augmentation
public import CatLib.HopfAlgebra.FiniteModuleRep.LeftKernel.Retraction

/-! # On an analogue of a Brauer theorem for fusion categories

Sebastian Burciu, [arXiv:1503.04601v1](https://arxiv.org/abs/1503.04601v1).
See the [coverage guide](README.md) for the scope of Theorem 3.9.
-/

open CatLib

-- Definition 3.7 and Theorem 3.9.
#check HasTrivialCharacterKernel
#check exists_nonzero_moment_of_isolated
#check BasedRingData.exists_power_of_trivial_kernel_table
#check BasedRingData.exists_power_of_trivial_kernel
#check tensorPower_coeff_iff
#check HasTrivialCharacterKernel.simple_power
#check HasTrivialCharacterKernel.embeds_sum
#check HasTrivialCharacterKernel.tensorGenerator

-- Proposition 3.14 and the spectral index in Section 4.
#check isTensorGenerator_iff_powerGenerates
#check IsTensorGenerator.trivialKernel
#check trivialKernel_iff_tensorGenerator
#check PositiveBasis.mem_leftSpectrum_iff
#check BasedRingData.eigenfunctional_on_power
#check BasedRingData.peripheral_iff_pow_eq_one
#check BasedRingData.imprimitivityIndex_eq_orderOf
#check BasedRingData.modEq_of_common_constituent
#check IsTensorGenerator.power_modEq
#check IsTensorGenerator.index_eq_universalCard
#check IsTensorGenerator.indexEquiv
#check IsTensorGenerator.indexEquiv_one
#check IsTensorGenerator.index_dvd_order

-- Theorems 4.1 and 4.2 and Corollaries 4.4 and 4.7 with the ambient spectral index.
#check PositiveBasis.normalized_eigenfunctional
#check PositiveBasis.leftSpectrum_embedding
#check PositiveBasis.index_embedding
#check ClosedSimpleClasses.fusionInclusion_injective
#check ClosedSimpleClasses.tensorIndex_obj
#check powerClasses.property_eq
#check powerClasses.generates
#check powerClasses.power_modEq
#check powerClasses.indexEquiv
#check powerClasses.indexEquiv_one
#check powerClasses.index_eq_universalCard
#check powerClasses.index_dvd_order
#check BasedRingData.peripheral_character
#check objectCharacterCenter
#check IsTensorGenerator.center_equiv
#check powerClasses.center_equiv
#check powerClasses.card_center

-- Definition 4.5 and the two kernel identities after (4.6).
#check BasedRingData.character_basis_bound
#check BasedRingData.kernel_adjoint_iff
#check BasedRingData.kernel_adjoint_sum_iff

-- Section 6, including (6.2), Corollary 6.3 and (6.5).
#check IsTensorGenerator.character_norm_iff
#check FusionCenter.kernel_iff_centralizes
#check FusionCenter.all_characters_modular
#check FusionCenter.generator_iff_unit_centralizer
#check FusionCenter.all_peripheral_iff_codegree
#check FusionCenter.all_peripheral_iff_invertible
#check FusionCenter.generator_peripheral_iff_invertible

-- Proposition 6.7 and the necessity of pseudo-unitarity.
#check FusionCenter.Restriction.character_average_real
#check FusionCenter.Restriction.fp_average
#check FusionCenter.Restriction.character_square
#check FusionCenter.Restriction.row_multiplicity
#check FusionCenter.Restriction.row_codegree
#check FusionCenter.Restriction.row_unique
#check FusionCenter.Restriction.supported_descent
#check FusionCenter.Restriction.kernel_iff
#check FusionCenter.Restriction.perron_obstruction
#check FusionCenter.Restriction.identity_iff
#check Fibonacci.other_root
#check Fibonacci.non_pseudo_unitary
#check Fibonacci.adjoint_counterexample

-- Theorem 3.9, failure for a reducible target.
#check CatLib.no_mono_double_simple
#check CatLib.FiniteVectorSpaces.brauer_counterexample

-- Equation (5.1), Hopf images and Corollary 5.8.
#check ClosedSimpleClasses.supportProjector_tensor_right
#check FiniteModuleRep.leftKernel
#check FiniteModuleRep.leftKernel.acts
#check FiniteModuleRep.leftKernel.mem_iff
#check FiniteModuleRep.leftKernel.unit
#check FiniteModuleRep.leftKernel.mul_tensor
#check FiniteModuleRep.leftKernel.of_retract
#check LeftCoideal.slice
#check LeftCoideal.slice_ext
#check LeftCoideal.slice_map
#check LeftCoideal.leg
#check LeftCoideal.leg_counit
#check LeftCoideal.comul_leg
#check FiniteModuleRep.leftKernel.coideal
#check FiniteModuleRep.leftKernel.leg_iff
#check FiniteModuleRep.leftKernel.projector
#check FiniteModuleRep.leftKernel.projector_apply
#check FiniteModuleRep.leftKernel.fixed_iff
#check FiniteModuleRep.leftKernel.counit_projector
#check FiniteModuleRep.leftKernel.projector_mem
#check FiniteModuleRep.leftKernel.pow
#check FiniteModuleRep.leftKernel.acts_of_generated
#check FiniteModuleRep.leftKernel.generated_iff
#check FiniteModuleRep.leftKernel.tensorGenerator_iff
#check HopfImage.generated_eq
#check HopfImage.quotient_scalar
#check HopfImage.quotient_zero
#check HopfImage.quotient_ideal
#check HopfImage.quotient_augmentation
#check HopfImage.quotient_leg
#check HopfImage.leftKernel_iff
#check HopfImage.leftKernel_le_iff

-- Theorem 5.11. Scalar subgroup, maximality for simples and a reducible counterexample.
#check BasedRingData.periodic_of_common
#check powerClasses.dual_mul_power
#check FiniteModuleRep.leftKernel.antitone
#check FiniteModuleRep.leftKernel.scalar
#check FiniteModuleRep.leftCenter
#check FiniteModuleRep.leftCenter.scalar_power
#check HopfImage.scalar_basis
#check HopfImage.periodic_action
#check HopfImage.scalar_image
#check HopfImage.lift_trivial
#check HopfImage.trivial_end
#check HopfImage.centerImage
#check HopfImage.lift_scalar
#check HopfImage.scalar_le
#check HopfImage.centerImage_eq
#check HopfImage.simple_central_scalar
#check HopfImage.bialgebra_scalar_powers
#check HopfImage.scalar_maximal
#check HopfImage.central_maximal
#check HopfImage.leftKernel_le_center
#check HopfImage.center_kernel
#check HopfImage.scalar_algebra_central
#check HopfImage.center_index
#check HopfImage.center_largest
#check HopfImage.faithful_quotient
#check HopfImage.faithful_index
#check HopfImage.Functions.flip
#check HopfImage.Functions.swap
#check HopfImage.Functions.counterexample

-- Burciu (5.6) and (5.10) on any left coideal with a character label.
#check LeftCoideal.Stable
#check LeftCoideal.Stable.exists_normalized
#check LeftCoideal.eval_leg
#check LeftCoideal.regular_leg
#check LeftCoideal.scalar_of_regular
#check LeftCoideal.Stable.map
#check HopfImage.kernel_propagates
#check HopfImage.quotientRegular_mem
#check HopfImage.quotientRegular_trace
#check HopfImage.quotient_involutive
#check HopfImage.Labels
#check HopfImage.kernel_iff

-- Theorem 5.5 from the simple summands of the adjoint double module.
#check LeftCoideal.classMap
#check LeftCoideal.classMap_counit
#check LeftCoideal.classMap_comul
#check LeftCoideal.classMap_leg
#check LeftCoideal.classMap_action
#check LeftCoideal.classMap_natural
#check LeftCoideal.Normal
#check LeftCoideal.Minimal
#check LeftCoideal.classMap_normal
#check LeftCoideal.Normal.double
#check LeftCoideal.exists_classMap
#check LeftCoideal.double_component
#check LeftCoideal.contains_class
#check LeftCoideal.classMap_minimal
#check LeftCoideal.multiplicity_one
#check LeftCoideal.piece_minimal
#check LeftCoideal.classMap_mem
#check LeftCoideal.selected
#check LeftCoideal.total
#check LeftCoideal.decompose
#check LeftCoideal.Minimal.eq_piece
#check HopfImage.trace_retract
#check HopfImage.trace_label
#check LeftCoideal.adjoint_trace
#check LeftCoideal.classTrace
#check LeftCoideal.Minimal.label
#check LeftCoideal.trace_onto
#check LeftCoideal.label_surjective
#check LeftCoideal.label_unique
#check LeftCoideal.normalized_central
#check LeftCoideal.label_injective
#check LeftCoideal.labelsEquiv
#check LeftCoideal.labelsEquiv_spec
#check LeftCoideal.character_kernel
#check HopfImage.complex_values
#check LeftCoideal.character_kernel_complex

-- Burciu Proposition 5.2(1), with the converse.
#check ClosedSimpleClasses.regularProduct_eq_iff

-- Burciu Proposition 5.2(2) via a module retraction.
#check LeftCoideal.counit_zero_of_orthogonal
#check LeftCoideal.trace_integral
#check LeftCoideal.trace_switch
#check LeftCoideal.trace_nondegenerate
#check LeftCoideal.trace_retraction
#check LeftCoideal.augmentationIdeal
#check LeftCoideal.adapted_mem
#check LeftCoideal.move
#check LeftCoideal.adjoint_counit
#check LeftCoideal.kill_right
#check LeftCoideal.kill_augmentation
#check LeftCoideal.le_of_retraction
#check LeftCoideal.augmentation_le_iff

-- Proposition 5.2(2) over arbitrary fields, without semisimplicity.
#check HomWeight.weight
#check HomWeight.add
#check HomWeight.le
#check HomWeight.copies
#check HomWeight.extension
#check HomWeight.split
#check LeftCoideal.coaction
#check LeftCoideal.include_coaction
#check LeftCoideal.coaction_counit
#check LeftCoideal.coaction_coassoc
#check LeftCoideal.transform
#check LeftCoideal.transform_cancel
#check LeftCoideal.twist
#check LeftCoideal.product
#check LeftCoideal.product_action
#check LeftCoideal.productMap
#check LeftCoideal.product_weight
#check LeftCoideal.twist_action
#check LeftCoideal.insert_component
#check LeftCoideal.freeIso
#check LeftCoideal.component_dual
#check LeftCoideal.combine
#check LeftCoideal.growth
#check LeftCoideal.simple_trivial
#check LeftCoideal.counit_epi
#check LeftCoideal.ambient_action
#check LeftCoideal.ambient_mono
#check LeftCoideal.retraction
#check LeftCoideal.augmentation_iff
