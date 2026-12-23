/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 22:23:06 +08:00
-/
module

public import CatLib.FusionCategory.Deligne.ExtensionDuality
public import CatLib.FusionCategory.Deligne.DualConstruction
public import CatLib.FusionCategory.Deligne.FromTranslations
public import CatLib.TensorCategory.Factorization.InducedDual
public import CatLib.FusionCategory.Deligne.FromFactorization
public import CatLib.TensorCategory.Factorization.FusionFromFunctor
public import CatLib.FusionCategory.Deligne.MarkedExtension
public import CatLib.FusionCategory.Deligne.ForwardClasses
public import CatLib.TensorCategory.RelativeSequence.MarkedPresentation
public import CatLib.FusionCategory.Deligne.ReverseClasses
public import CatLib.TensorCategory.Factorization.ExtensionEquivalence
public import CatLib.FusionCategory.Deligne.GroupTheoreticalPartner
public import CatLib.FusionCategory.Deligne.SubgroupExtension
public import CatLib.FusionCategory.Deligne.RepresentationKernel

/-! # Exact factorizations and extensions of fusion categories

Shlomo Gelaki, [arXiv:1603.01568v2](https://arxiv.org/abs/1603.01568v2).
See the [guide](README.md) for scope.
-/

open CatLib.ClosedSimpleClasses

-- Definitions 3.1 and 3.4, Lemma 3.2 and Corollary 3.3.
#check productSupport
#check Factors
#check productFPDim_mul_inf
#check factorization_bound
#check factors_iff_dim
#check ExactFactorization
#check ExactFactorization.symm
#check exactFactorization_iff_dim

-- Lemma 3.7 and Theorem 3.8.
#check tensorProduct_hom_finrank
#check simple_tensorProduct
#check mixed_product_injective
#check UniqueSimpleProducts
#check exactFactorization_iff
#check ExactFactorization.labelEquiv
#check ExactFactorization.repIso

-- Corollary 3.9.
#check projective_of_unit_intersection
#check CatLib.DeligneTensorProduct.monoidalLift
#check ExactFactorization.isEquivalence_lift
#check ExactFactorization.tensor_equivalence

-- Theorem 4.1. Regular extensions and the two applications of duality.
#check CatLib.RelativeSequence.orbit_equivalence
#check CatLib.ModuleFunctor.regularEvaluation
#check CatLib.ModuleFunctor.regularEvaluation_monoidal
#check CatLib.RelativeSequence.Translations.embedding
#check CatLib.RelativeSequence.mixed_orbit
#check CatLib.RelativeSequence.orbit_intersection
#check CatLib.RelativeSequence.factor_of_orbit
#check CatLib.RelativeSequence.regular_factorization
#check CatLib.RelativeSequence.dual_factorization
#check ExactFactorization.ordered_equivalence
#check ExactFactorization.product
#check ExactFactorization.extends_action
#check ExactFactorization.sliceLinear
#check ExactFactorization.closed
#check ExactFactorization.regular_exact
#check ExactFactorization.dual_extension

-- Theorem 4.1. Both constructions with the dual action and translations derived.
#check CatLib.RelativeSequence.dualTranslations
#check CatLib.RelativeSequence.dual_factorization_action
#check CatLib.ClosedSimpleClasses.ExactFactorization.dual_extension_action

-- Theorem 4.1(i). Both embeddings and all three dual models are constructed.
#check CatLib.RelativeSequence.regular_dual_orbit
#check CatLib.RelativeSequence.DualModel.fusion
#check CatLib.RelativeSequence.exists_fusion_dual_factorization

-- Theorem 4.1(ii) — induced module category and dual embedding.
#check CatLib.RightModules.imageFree
#check CatLib.RightModules.imageAction
#check CatLib.RightModules.exteriorFree
#check CatLib.RightModules.exteriorFree_unit
#check CatLib.tensorByBimodule.imageIso
#check CatLib.tensorByBimodule.π_imageIso
#check CatLib.tensorByBimodule.imageTensor
#check CatLib.tensorByBimodule.image_naturality
#check CatLib.FiniteFactorization.freeHom
#check CatLib.FiniteFactorization.image_exact
#check CatLib.FiniteFactorization.modulePairing
#check CatLib.FiniteFactorization.modulePairing_map
#check CatLib.FiniteFactorization.exteriorHom
#check CatLib.FiniteFactorization.exteriorHom_pair
#check CatLib.FiniteFactorization.modulePairing_bijective
#check CatLib.FiniteFactorization.Exact.moduleProduct
#check CatLib.FiniteFactorization.cancel_translate
#check CatLib.FiniteFactorization.Exact.module_transitive
#check CatLib.FiniteFactorization.image_not_zero
#check CatLib.FiniteFactorization.induced_embedding

-- Theorem 4.1(ii) from the original factorization and the module over the second factor.
#check CatLib.FiniteFactorization.reverseUnit
#check CatLib.FiniteFactorization.reverseTensor
#check CatLib.FiniteFactorization.Exact.inducedProduct
#check CatLib.FiniteFactorization.inducedSlice
#check CatLib.FiniteFactorization.slice_embedding
#check CatLib.FiniteFactorization.induced_extends
#check CatLib.FiniteFactorization.Exact.dimension_product
#check CatLib.FiniteFactorization.induced_exact
#check CatLib.ClosedSimpleClasses.ExactFactorization.exists_dual_extension

-- Forward factorization from a dominant monoidal functor and the index bound.
#check CatLib.RelativeSequence.fusion_factorization_of_functor
#check CatLib.RelativeSequence.fusion_factorization_of_sequence

-- The quotient functor obtained from the exact factorization.
#check CatLib.RelativeSequence.ExteriorRight.FunctorPresentation
#check CatLib.ClosedSimpleClasses.ExactFactorization.exists_dual_sequence

-- Retain the specified kernel module, including its action constraints.
#check CatLib.ClosedSimpleClasses.ExactFactorization.marked_extension

-- Fusion subcategories of a marked forward diagram.
#check CatLib.FiniteFactorization.Exact.fusion_images
#check CatLib.RelativeSequence.Extension.IsForward.fusion
#check CatLib.RelativeSequence.Extension.alphaM
#check CatLib.RelativeSequence.Extension.alpha_eq

-- Definition 3.1(ii) and marked extensions.
#check CatLib.RelativeSequence.Extension.ofSequence
#check CatLib.RelativeSequence.Extension.conditions

-- Theorem 4.1(ii) including the regular case and independence of choices.
#check CatLib.ClosedSimpleClasses.ExactFactorization.diagram
#check CatLib.ClosedSimpleClasses.ExactFactorization.regular_sequence
#check CatLib.ClosedSimpleClasses.ExactFactorization.reverse_is_fusion
#check CatLib.ClosedSimpleClasses.ExactFactorization.reverse_classes

-- Inverse comparison with matching module and regular dual endpoints.
#check CatLib.RelativeSequence.Extension.IsForward.recover
#check CatLib.RelativeSequence.Extension.reverse_alpha
#check CatLib.FiniteFactorization.Diagram.IsReverse.recover
#check CatLib.FiniteFactorization.alpha_beta
#check CatLib.RelativeSequence.Extension.factorizationEquiv

-- Corollary 4.2 with the same kernel module and quotient.
#check CatLib.RelativeSequence.DualModel.Sends
#check CatLib.RelativeSequence.DualModel.common_witness
#check CatLib.RelativeSequence.Extension.IsForward.partners
#check CatLib.RelativeSequence.Extension.group_theoretical_partner

-- Equation (4) and Corollary 4.2 at the subgroup algebras.
#check CatLib.FiniteFactorization.Diagram.unreversed_exact
#check CatLib.FiniteFactorization.Diagram.unreverse
#check CatLib.RelativeSequence.DualModel.precomposition_transport
#check CatLib.RelativeSequence.Extension.Prescribed
#check CatLib.RelativeSequence.Extension.prescribed_partner
#check CatLib.RelativeSequence.MixedExtensions
#check CatLib.RelativeSequence.mixed_extensions
#check CatLib.GroupTheoreticalCategory.multiplication_cochain
#check CatLib.GroupTheoreticalCategory.subgroup_witness
#check CatLib.GroupTheoreticalCategory.subgroup_extension

-- Example 4.3 with both fixed kernels and finite group coordinates.
#check CatLib.RelativeSequence.MixedAt
#check CatLib.RelativeSequence.mixed_at
#check CatLib.GroupTheoreticalCategory.graded_kernel
#check CatLib.FiniteFunctions.restrictSubgroup
#check CatLib.FiniteFunctions.restrictSubgroup_surjective
#check CatLib.FiniteFunctions.cochainUnit
#check CatLib.FiniteFunctions.eval_cochain
#check CatLib.FiniteFunctions.eval_cochain_inv
#check CatLib.FiniteFunctions.cochainTwist
#check CatLib.FiniteFunctions.cochain_boundary
#check CatLib.FiniteFunctions.evaluations
#check CatLib.FiniteFunctions.evaluations_injective
#check CatLib.FiniteFunctions.evaluationBasis
#check CatLib.FiniteFunctions.evaluationBasis_apply
#check CatLib.CoordinateCocycle.semisimple_pair
#check CatLib.CoordinateCocycle.FusionExtensions
#check CatLib.CoordinateCocycle.fusion_representation
#check CatLib.CoordinateCocycle.group_kernel
