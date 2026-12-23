/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 22:23:09 +08:00
-/
import CatLib.FusionCategory.Deligne.ExtensionDuality
import CatLib.FusionCategory.Deligne.DualConstruction
import CatLib.FusionCategory.Deligne.FromTranslations
import CatLib.TensorCategory.Factorization.InducedDual
import CatLib.FusionCategory.Deligne.FromFactorization
import CatLib.TensorCategory.Factorization.FusionFromFunctor
import CatLib.FusionCategory.Deligne.MarkedExtension
import CatLib.FusionCategory.Deligne.ForwardClasses
import CatLib.TensorCategory.RelativeSequence.MarkedPresentation
import CatLib.FusionCategory.Deligne.ReverseClasses
import CatLib.TensorCategory.Factorization.ExtensionEquivalence
import CatLib.FusionCategory.Deligne.GroupTheoreticalPartner
import CatLib.FusionCategory.Deligne.SubgroupExtension
import CatLib.FusionCategory.Deligne.RepresentationKernel

/-! # Exact factorization with no ambient braiding -/

open CategoryTheory CatLib CatLib.ClosedSimpleClasses

example {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C] [FusionCategory k C]
    [Fintype (SimpleClass C)] (S T : ClosedSimpleClasses k C)
    (h : S.UniqueSimpleProducts T) :
    T.UniqueSimpleProducts S ∧ S.fpDim * T.fpDim = fusionGlobalFPDim (C := C) k :=
  ⟨h.exactFactorization.symm.unique, ((exactFactorization_iff_dim S T).mp h.exactFactorization).2⟩

-- Definitions 3.1 and 3.4, Lemma 3.2 and Corollary 3.3.
#print axioms productSupport
#print axioms Factors
#print axioms productFPDim_mul_inf
#print axioms factorization_bound
#print axioms factors_iff_dim
#print axioms ExactFactorization
#print axioms ExactFactorization.symm
#print axioms exactFactorization_iff_dim

-- Lemma 3.7 and Theorem 3.8.
#print axioms tensorProduct_hom_finrank
#print axioms simple_tensorProduct
#print axioms mixed_product_injective
#print axioms UniqueSimpleProducts
#print axioms exactFactorization_iff
#print axioms ExactFactorization.labelEquiv
#print axioms ExactFactorization.repIso

-- Corollary 3.9.
#print axioms projective_of_unit_intersection
#print axioms CatLib.DeligneTensorProduct.monoidalLift
#print axioms ExactFactorization.isEquivalence_lift
#print axioms ExactFactorization.tensor_equivalence

-- Theorem 4.1. Regular extensions and the two applications of duality.
#print axioms CatLib.RelativeSequence.orbit_equivalence
#print axioms CatLib.ModuleFunctor.regularEvaluation
#print axioms CatLib.ModuleFunctor.regularEvaluation_monoidal
#print axioms CatLib.RelativeSequence.Translations.embedding
#print axioms CatLib.RelativeSequence.mixed_orbit
#print axioms CatLib.RelativeSequence.orbit_intersection
#print axioms CatLib.RelativeSequence.factor_of_orbit
#print axioms CatLib.RelativeSequence.regular_factorization
#print axioms CatLib.RelativeSequence.dual_factorization
#print axioms ExactFactorization.ordered_equivalence
#print axioms ExactFactorization.product
#print axioms ExactFactorization.extends_action
#print axioms ExactFactorization.sliceLinear
#print axioms ExactFactorization.closed
#print axioms ExactFactorization.regular_exact
#print axioms ExactFactorization.dual_extension

-- Theorem 4.1. Both constructions with the dual action and translations derived.
#print axioms CatLib.RelativeSequence.dualTranslations
#print axioms CatLib.RelativeSequence.dual_factorization_action
#print axioms CatLib.ClosedSimpleClasses.ExactFactorization.dual_extension_action

-- Theorem 4.1(i). Both embeddings and all three dual models are constructed.
#print axioms CatLib.RelativeSequence.regular_dual_orbit
#print axioms CatLib.RelativeSequence.DualModel.fusion
#print axioms CatLib.RelativeSequence.exists_fusion_dual_factorization

-- Theorem 4.1(ii) — induced module category and dual embedding.
#print axioms CatLib.RightModules.imageFree
#print axioms CatLib.RightModules.imageAction
#print axioms CatLib.RightModules.exteriorFree
#print axioms CatLib.RightModules.exteriorFree_unit
#print axioms CatLib.tensorByBimodule.imageIso
#print axioms CatLib.tensorByBimodule.π_imageIso
#print axioms CatLib.tensorByBimodule.imageTensor
#print axioms CatLib.tensorByBimodule.image_naturality
#print axioms CatLib.FiniteFactorization.freeHom
#print axioms CatLib.FiniteFactorization.image_exact
#print axioms CatLib.FiniteFactorization.modulePairing
#print axioms CatLib.FiniteFactorization.modulePairing_map
#print axioms CatLib.FiniteFactorization.exteriorHom
#print axioms CatLib.FiniteFactorization.exteriorHom_pair
#print axioms CatLib.FiniteFactorization.modulePairing_bijective
#print axioms CatLib.FiniteFactorization.Exact.moduleProduct
#print axioms CatLib.FiniteFactorization.cancel_translate
#print axioms CatLib.FiniteFactorization.Exact.module_transitive
#print axioms CatLib.FiniteFactorization.image_not_zero
#print axioms CatLib.FiniteFactorization.induced_embedding

-- Theorem 4.1(ii) from the original factorization and the module over the second factor.
#print axioms CatLib.FiniteFactorization.reverseUnit
#print axioms CatLib.FiniteFactorization.reverseTensor
#print axioms CatLib.FiniteFactorization.Exact.inducedProduct
#print axioms CatLib.FiniteFactorization.inducedSlice
#print axioms CatLib.FiniteFactorization.slice_embedding
#print axioms CatLib.FiniteFactorization.induced_extends
#print axioms CatLib.FiniteFactorization.Exact.dimension_product
#print axioms CatLib.FiniteFactorization.induced_exact
#print axioms CatLib.ClosedSimpleClasses.ExactFactorization.exists_dual_extension

-- Forward factorization from a dominant monoidal functor and the index bound.
#print axioms CatLib.RelativeSequence.fusion_factorization_of_functor
#print axioms CatLib.RelativeSequence.fusion_factorization_of_sequence

-- The quotient functor obtained from the exact factorization.
#print axioms CatLib.RelativeSequence.ExteriorRight.FunctorPresentation
#print axioms CatLib.ClosedSimpleClasses.ExactFactorization.exists_dual_sequence

-- Retain the specified kernel module, including its action constraints.
#print axioms CatLib.ClosedSimpleClasses.ExactFactorization.marked_extension

-- Fusion subcategories of a marked forward diagram.
#print axioms CatLib.FiniteFactorization.Exact.fusion_images
#print axioms CatLib.RelativeSequence.Extension.IsForward.fusion
#print axioms CatLib.RelativeSequence.Extension.alphaM
#print axioms CatLib.RelativeSequence.Extension.alpha_eq

-- Definition 3.1(ii) and marked extensions.
#print axioms CatLib.RelativeSequence.Extension.ofSequence
#print axioms CatLib.RelativeSequence.Extension.conditions

-- Theorem 4.1(ii) including the regular case and independence of choices.
#print axioms CatLib.ClosedSimpleClasses.ExactFactorization.diagram
#print axioms CatLib.ClosedSimpleClasses.ExactFactorization.regular_sequence
#print axioms CatLib.ClosedSimpleClasses.ExactFactorization.reverse_is_fusion
#print axioms CatLib.ClosedSimpleClasses.ExactFactorization.reverse_classes

-- Inverse comparison with matching module and regular dual endpoints.
#print axioms CatLib.RelativeSequence.Extension.IsForward.recover
#print axioms CatLib.RelativeSequence.Extension.reverse_alpha
#print axioms CatLib.FiniteFactorization.Diagram.IsReverse.recover
#print axioms CatLib.FiniteFactorization.alpha_beta
#print axioms CatLib.RelativeSequence.Extension.factorizationEquiv

-- Corollary 4.2 with the same kernel module and quotient.
#print axioms CatLib.RelativeSequence.DualModel.Sends
#print axioms CatLib.RelativeSequence.DualModel.common_witness
#print axioms CatLib.RelativeSequence.Extension.IsForward.partners
#print axioms CatLib.RelativeSequence.Extension.group_theoretical_partner

-- Equation (4) and Corollary 4.2 at the subgroup algebras.
#print axioms CatLib.FiniteFactorization.Diagram.unreversed_exact
#print axioms CatLib.FiniteFactorization.Diagram.unreverse
#print axioms CatLib.RelativeSequence.DualModel.precomposition_transport
#print axioms CatLib.RelativeSequence.Extension.Prescribed
#print axioms CatLib.RelativeSequence.Extension.prescribed_partner
#print axioms CatLib.RelativeSequence.MixedExtensions
#print axioms CatLib.RelativeSequence.mixed_extensions
#print axioms CatLib.GroupTheoreticalCategory.multiplication_cochain
#print axioms CatLib.GroupTheoreticalCategory.subgroup_witness
#print axioms CatLib.GroupTheoreticalCategory.subgroup_extension

-- Example 4.3 with both fixed kernels and finite group coordinates.
#print axioms CatLib.RelativeSequence.MixedAt
#print axioms CatLib.RelativeSequence.mixed_at
#print axioms CatLib.GroupTheoreticalCategory.graded_kernel
#print axioms CatLib.FiniteFunctions.restrictSubgroup
#print axioms CatLib.FiniteFunctions.restrictSubgroup_surjective
#print axioms CatLib.FiniteFunctions.cochainUnit
#print axioms CatLib.FiniteFunctions.eval_cochain
#print axioms CatLib.FiniteFunctions.eval_cochain_inv
#print axioms CatLib.FiniteFunctions.cochainTwist
#print axioms CatLib.FiniteFunctions.cochain_boundary
#print axioms CatLib.FiniteFunctions.evaluations
#print axioms CatLib.FiniteFunctions.evaluations_injective
#print axioms CatLib.FiniteFunctions.evaluationBasis
#print axioms CatLib.FiniteFunctions.evaluationBasis_apply
#print axioms CatLib.CoordinateCocycle.semisimple_pair
#print axioms CatLib.CoordinateCocycle.FusionExtensions
#print axioms CatLib.CoordinateCocycle.fusion_representation
#print axioms CatLib.CoordinateCocycle.group_kernel
