/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 20:48:36 +08:00
-/
import CatLib.FusionCategory.Grading.GeneratorIndex
import CatLib.FusionCategory.Grading.CharacterCenter
import CatLib.FusionRing.Grading.CenterKernel
import CatLib.FusionCategory.Grading.ModularGenerator
import CatLib.Models.Fibonacci.AdjointKernel
import CatLib.Models.FiniteVectorSpaces.Brauer
import CatLib.HopfAlgebra.FiniteModuleRep.LeftKernel.Coinvariants
import CatLib.HopfAlgebra.FiniteModuleRep.LeftKernel.CenterIndex
import CatLib.HopfAlgebra.FiniteModuleRep.LeftKernel.CharacterTest
import CatLib.HopfAlgebra.FiniteModuleRep.LeftKernel.LabelExhaustion
import CatLib.FusionCategory.Dimension.RegularInclusion
import CatLib.HopfAlgebra.FiniteModuleRep.LeftKernel.Augmentation
import CatLib.HopfAlgebra.FiniteModuleRep.LeftKernel.Retraction

/-! # Burnside–Brauer for a braided fusion category -/

open CategoryTheory MonoidalCategory CatLib
open scoped Classical
attribute [local instance] Abelian.hasFiniteBiproducts

variable (k : Type*) [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C] [BraidedCategory C] [Fintype (SimpleClass C)]

example {X : C} (h : HasTrivialCharacterKernel k X) (Y : C) [Simple Y] :
    ∃ n : ℕ, n < Fintype.card (SimpleClass C) ∧ ∃ f : Y ⟶ tensorPowerObject X n, Mono f :=
  h.simple_power k (fusionClassBasis_comm k) Y

#print axioms HasTrivialCharacterKernel
#print axioms exists_nonzero_moment_of_isolated
#print axioms BasedRingData.exists_power_of_trivial_kernel_table
#print axioms BasedRingData.exists_power_of_trivial_kernel
#print axioms tensorPower_coeff_iff
#print axioms HasTrivialCharacterKernel.simple_power
#print axioms HasTrivialCharacterKernel.embeds_sum
#print axioms HasTrivialCharacterKernel.tensorGenerator

-- Proposition 3.14 and the spectral index in Section 4.
#print axioms isTensorGenerator_iff_powerGenerates
#print axioms IsTensorGenerator.trivialKernel
#print axioms trivialKernel_iff_tensorGenerator
#print axioms PositiveBasis.mem_leftSpectrum_iff
#print axioms BasedRingData.eigenfunctional_on_power
#print axioms BasedRingData.peripheral_iff_pow_eq_one
#print axioms BasedRingData.imprimitivityIndex_eq_orderOf
#print axioms BasedRingData.modEq_of_common_constituent
#print axioms IsTensorGenerator.power_modEq
#print axioms IsTensorGenerator.index_eq_universalCard
#print axioms IsTensorGenerator.indexEquiv
#print axioms IsTensorGenerator.indexEquiv_one
#print axioms IsTensorGenerator.index_dvd_order

-- The index calculation itself uses no braiding.
omit [BraidedCategory C] in
example {X : C} [Simple X] (h : IsTensorGenerator X) :
    Nonempty (Multiplicative (ZMod (tensorIndex k X)) ≃* fusionUniversalGradingGroup k C) ∧
      tensorIndex k X ∣ simpleTensorOrder k X :=
  ⟨⟨h.indexEquiv k⟩, h.index_dvd_order k⟩

-- Theorems 4.1 and 4.2 and Corollaries 4.4 and 4.7 with the ambient spectral index.
#print axioms PositiveBasis.normalized_eigenfunctional
#print axioms PositiveBasis.leftSpectrum_embedding
#print axioms PositiveBasis.index_embedding
#print axioms ClosedSimpleClasses.fusionInclusion_injective
#print axioms ClosedSimpleClasses.tensorIndex_obj
#print axioms powerClasses.property_eq
#print axioms powerClasses.generates
#print axioms powerClasses.power_modEq
#print axioms powerClasses.indexEquiv
#print axioms powerClasses.indexEquiv_one
#print axioms powerClasses.index_eq_universalCard
#print axioms powerClasses.index_dvd_order
#print axioms BasedRingData.peripheral_character
#print axioms objectCharacterCenter
#print axioms IsTensorGenerator.center_equiv
#print axioms powerClasses.center_equiv
#print axioms powerClasses.card_center

-- Definition 4.5 and the two kernel identities after (4.6).
#print axioms BasedRingData.character_basis_bound
#print axioms BasedRingData.kernel_adjoint_iff
#print axioms BasedRingData.kernel_adjoint_sum_iff

-- Section 6, including (6.2), Corollary 6.3 and (6.5).
#print axioms IsTensorGenerator.character_norm_iff
#print axioms FusionCenter.kernel_iff_centralizes
#print axioms FusionCenter.all_characters_modular
#print axioms FusionCenter.generator_iff_unit_centralizer
#print axioms FusionCenter.all_peripheral_iff_codegree
#print axioms FusionCenter.all_peripheral_iff_invertible
#print axioms FusionCenter.generator_peripheral_iff_invertible

-- Proposition 6.7 and the necessity of pseudo-unitarity.
#print axioms FusionCenter.Restriction.character_average_real
#print axioms FusionCenter.Restriction.fp_average
#print axioms FusionCenter.Restriction.character_square
#print axioms FusionCenter.Restriction.row_multiplicity
#print axioms FusionCenter.Restriction.row_codegree
#print axioms FusionCenter.Restriction.row_unique
#print axioms FusionCenter.Restriction.supported_descent
#print axioms FusionCenter.Restriction.kernel_iff
#print axioms FusionCenter.Restriction.perron_obstruction
#print axioms FusionCenter.Restriction.identity_iff
#print axioms Fibonacci.other_root
#print axioms Fibonacci.non_pseudo_unitary
#print axioms Fibonacci.adjoint_counterexample

-- Theorem 3.9, failure for a reducible target.
#print axioms CatLib.no_mono_double_simple
#print axioms CatLib.FiniteVectorSpaces.brauer_counterexample

-- Equation (5.1), Hopf images and Corollary 5.8.
#print axioms ClosedSimpleClasses.supportProjector_tensor_right
#print axioms FiniteModuleRep.leftKernel
#print axioms FiniteModuleRep.leftKernel.acts
#print axioms FiniteModuleRep.leftKernel.mem_iff
#print axioms FiniteModuleRep.leftKernel.unit
#print axioms FiniteModuleRep.leftKernel.mul_tensor
#print axioms FiniteModuleRep.leftKernel.of_retract
#print axioms LeftCoideal.slice
#print axioms LeftCoideal.slice_ext
#print axioms LeftCoideal.slice_map
#print axioms LeftCoideal.leg
#print axioms LeftCoideal.leg_counit
#print axioms LeftCoideal.comul_leg
#print axioms FiniteModuleRep.leftKernel.coideal
#print axioms FiniteModuleRep.leftKernel.leg_iff
#print axioms FiniteModuleRep.leftKernel.projector
#print axioms FiniteModuleRep.leftKernel.projector_apply
#print axioms FiniteModuleRep.leftKernel.fixed_iff
#print axioms FiniteModuleRep.leftKernel.counit_projector
#print axioms FiniteModuleRep.leftKernel.projector_mem
#print axioms FiniteModuleRep.leftKernel.pow
#print axioms FiniteModuleRep.leftKernel.acts_of_generated
#print axioms FiniteModuleRep.leftKernel.generated_iff
#print axioms FiniteModuleRep.leftKernel.tensorGenerator_iff
#print axioms HopfImage.generated_eq
#print axioms HopfImage.quotient_scalar
#print axioms HopfImage.quotient_zero
#print axioms HopfImage.quotient_ideal
#print axioms HopfImage.quotient_augmentation
#print axioms HopfImage.quotient_leg
#print axioms HopfImage.leftKernel_iff
#print axioms HopfImage.leftKernel_le_iff

-- Theorem 5.11. Scalar subgroup, maximality for simples and a reducible counterexample.
#print axioms BasedRingData.periodic_of_common
#print axioms powerClasses.dual_mul_power
#print axioms FiniteModuleRep.leftKernel.antitone
#print axioms FiniteModuleRep.leftKernel.scalar
#print axioms FiniteModuleRep.leftCenter
#print axioms FiniteModuleRep.leftCenter.scalar_power
#print axioms HopfImage.scalar_basis
#print axioms HopfImage.periodic_action
#print axioms HopfImage.scalar_image
#print axioms HopfImage.lift_trivial
#print axioms HopfImage.trivial_end
#print axioms HopfImage.centerImage
#print axioms HopfImage.lift_scalar
#print axioms HopfImage.scalar_le
#print axioms HopfImage.centerImage_eq
#print axioms HopfImage.simple_central_scalar
#print axioms HopfImage.bialgebra_scalar_powers
#print axioms HopfImage.scalar_maximal
#print axioms HopfImage.central_maximal
#print axioms HopfImage.leftKernel_le_center
#print axioms HopfImage.center_kernel
#print axioms HopfImage.scalar_algebra_central
#print axioms HopfImage.center_index
#print axioms HopfImage.center_largest
#print axioms HopfImage.faithful_quotient
#print axioms HopfImage.faithful_index
#print axioms HopfImage.Functions.flip
#print axioms HopfImage.Functions.swap
#print axioms HopfImage.Functions.counterexample

-- Burciu (5.6) and (5.10) on any left coideal with a character label.
#print axioms LeftCoideal.Stable
#print axioms LeftCoideal.Stable.exists_normalized
#print axioms LeftCoideal.eval_leg
#print axioms LeftCoideal.regular_leg
#print axioms LeftCoideal.scalar_of_regular
#print axioms LeftCoideal.Stable.map
#print axioms HopfImage.kernel_propagates
#print axioms HopfImage.quotientRegular_mem
#print axioms HopfImage.quotientRegular_trace
#print axioms HopfImage.quotient_involutive
#print axioms HopfImage.Labels
#print axioms HopfImage.kernel_iff

-- Theorem 5.5 from the simple summands of the adjoint double module.
#print axioms LeftCoideal.classMap
#print axioms LeftCoideal.classMap_counit
#print axioms LeftCoideal.classMap_comul
#print axioms LeftCoideal.classMap_leg
#print axioms LeftCoideal.classMap_action
#print axioms LeftCoideal.classMap_natural
#print axioms LeftCoideal.Normal
#print axioms LeftCoideal.Minimal
#print axioms LeftCoideal.classMap_normal
#print axioms LeftCoideal.Normal.double
#print axioms LeftCoideal.exists_classMap
#print axioms LeftCoideal.double_component
#print axioms LeftCoideal.contains_class
#print axioms LeftCoideal.classMap_minimal
#print axioms LeftCoideal.multiplicity_one
#print axioms LeftCoideal.piece_minimal
#print axioms LeftCoideal.classMap_mem
#print axioms LeftCoideal.selected
#print axioms LeftCoideal.total
#print axioms LeftCoideal.decompose
#print axioms LeftCoideal.Minimal.eq_piece
#print axioms HopfImage.trace_retract
#print axioms HopfImage.trace_label
#print axioms LeftCoideal.adjoint_trace
#print axioms LeftCoideal.classTrace
#print axioms LeftCoideal.Minimal.label
#print axioms LeftCoideal.trace_onto
#print axioms LeftCoideal.label_surjective
#print axioms LeftCoideal.label_unique
#print axioms LeftCoideal.normalized_central
#print axioms LeftCoideal.label_injective
#print axioms LeftCoideal.labelsEquiv
#print axioms LeftCoideal.labelsEquiv_spec
#print axioms LeftCoideal.character_kernel
#print axioms HopfImage.complex_values
#print axioms LeftCoideal.character_kernel_complex

-- Burciu Proposition 5.2(1), with the converse.
#print axioms ClosedSimpleClasses.regularProduct_eq_iff

-- Burciu Proposition 5.2(2) via a module retraction.
#print axioms LeftCoideal.counit_zero_of_orthogonal
#print axioms LeftCoideal.trace_integral
#print axioms LeftCoideal.trace_switch
#print axioms LeftCoideal.trace_nondegenerate
#print axioms LeftCoideal.trace_retraction
#print axioms LeftCoideal.augmentationIdeal
#print axioms LeftCoideal.adapted_mem
#print axioms LeftCoideal.move
#print axioms LeftCoideal.adjoint_counit
#print axioms LeftCoideal.kill_right
#print axioms LeftCoideal.kill_augmentation
#print axioms LeftCoideal.le_of_retraction
#print axioms LeftCoideal.augmentation_le_iff

-- Proposition 5.2(2) over arbitrary fields, without semisimplicity.
#print axioms HomWeight.weight
#print axioms HomWeight.add
#print axioms HomWeight.le
#print axioms HomWeight.copies
#print axioms HomWeight.extension
#print axioms HomWeight.split
#print axioms LeftCoideal.coaction
#print axioms LeftCoideal.include_coaction
#print axioms LeftCoideal.coaction_counit
#print axioms LeftCoideal.coaction_coassoc
#print axioms LeftCoideal.transform
#print axioms LeftCoideal.transform_cancel
#print axioms LeftCoideal.twist
#print axioms LeftCoideal.product
#print axioms LeftCoideal.product_action
#print axioms LeftCoideal.productMap
#print axioms LeftCoideal.product_weight
#print axioms LeftCoideal.twist_action
#print axioms LeftCoideal.insert_component
#print axioms LeftCoideal.freeIso
#print axioms LeftCoideal.component_dual
#print axioms LeftCoideal.combine
#print axioms LeftCoideal.growth
#print axioms LeftCoideal.simple_trivial
#print axioms LeftCoideal.counit_epi
#print axioms LeftCoideal.ambient_action
#print axioms LeftCoideal.ambient_mono
#print axioms LeftCoideal.retraction
#print axioms LeftCoideal.augmentation_iff
