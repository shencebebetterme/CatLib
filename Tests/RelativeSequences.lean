/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 12:29:31 +08:00
-/
module

import CatLib.TensorCategory.RelativeSequence
import CatLib.TensorCategory.RelativeSequence.DualRatio
import CatLib.TensorCategory.RelativeSequence.VectorCriterion
import CatLib.TensorCategory.ScalarEquivalence
import CatLib.TensorCategory.RelativeSequence.FunctorCriterion
import CatLib.TensorCategory.RelativeSequence.ForwardComparison
import CatLib.TensorCategory.RelativeSequence.InductionComparison
import CatLib.TensorCategory.RelativeSequence.RestrictionAction
import CatLib.TensorCategory.RelativeSequence.ExteriorModel
import CatLib.TensorCategory.RelativeSequence.DualTranslations
import CatLib.TensorCategory.RelativeSequence.RegularDualOrbit
import CatLib.TensorCategory.RelativeSequence.DualTransport
import CatLib.TensorCategory.RelativeSequence.SliceExactness
import CatLib.TensorCategory.RelativeSequence.NormalQuotient
import CatLib.TensorCategory.RelativeSequence.NormalSubobject
import CatLib.TensorCategory.RelativeSequence.SubquotientDominance
import CatLib.TensorCategory.RelativeSequence.IndexRealization
import CatLib.TensorCategory.RelativeSequence.CanonicalTranslations
import CatLib.TensorCategory.RelativeSequence.TargetCriterion
import CatLib.TensorCategory.RelativeSequence.TargetPairs
import CatLib.TensorCategory.RelativeSequence.TargetExactness
import CatLib.TensorCategory.Module.FreeRelativeProduct
import CatLib.TensorCategory.RelativeSequence.FromKernel
import CatLib.TensorCategory.RelativeSequence.GeneralBaseChange
import CatLib.TensorCategory.RelativeSequence.InducedEmbedding
import CatLib.TensorCategory.RelativeSequence.DualExistence
import CatLib.TensorCategory.RelativeSequence.MarkedDuality
import CatLib.TensorCategory.RelativeSequence.Representatives
import CatLib.TensorCategory.Module.DualTriangle
import CatLib.TensorCategory.Module.ExtensionSquare
import CatLib.TensorCategory.RelativeSequence.MarkedOrbit
import CatLib.TensorCategory.RelativeSequence.MarkedPresentation
import CatLib.FusionCategory.Deligne.RegularCounterexample
import CatLib.TensorCategory.RelativeSequence.NoActionComparison
import CatLib.TensorCategory.RelativeSequence.TransposeLift
import CatLib.TensorCategory.RelativeSequence.TransposeRestriction
import CatLib.TensorCategory.RelativeSequence.CommonDual
import CatLib.TensorCategory.RelativeSequence.MoritaUnion
import CatLib.TensorCategory.RelativeSequence.ExchangeClasses
import CatLib.TensorCategory.Module.RelativeFamilyActions
import CatLib.TensorCategory.RelativeSequence.BalancedPair
import CatLib.TensorCategory.RelativeSequence.ExchangeRepresentative
import CatLib.TensorCategory.RelativeSequence.ExchangeRestriction
import CatLib.TensorCategory.RelativeSequence.ExchangeComparison
import CatLib.TensorCategory.RelativeSequence.ExtensionAlgebra
import CatLib.TensorCategory.Module.InductionExactness
import CatLib.TensorCategory.RelativeSequence.DeligneIndex
import CatLib.TensorCategory.RelativeSequence.GroupScale
import CatLib.TensorCategory.Module.Dimension.Bimodule
import CatLib.CategoryTheory.Monoidal.Duality.Projectives

/-! # Exact sequences of tensor categories with respect to a module category

Pavel Etingof and Shlomo Gelaki,
[arXiv:1504.01300v1](https://arxiv.org/abs/1504.01300v1).
-/

open CatLib CatLib.RelativeSequence

-- Section 2. Generators and dimensions.
#print axioms TransitiveAction
#print axioms IsIndecomposableModuleCategory.transitive
#print axioms TransitiveAction.indecomposable
#print axioms ModuleWeight.proportional
#print axioms ModuleWeight.internal
#print axioms ModuleWeight.exact
#print axioms ModuleWeight.normalization
#print axioms ModuleWeight.commuting
#print axioms slice
#print axioms sliceHom
#print axioms Extends
#print axioms RelativeSequence.action
#print axioms Surjective
#print axioms surjective_iff
#print axioms Extends.transitive
#print axioms Extends.exactAction
#print axioms BaseChange.transitive
#print axioms Extends.factor
#print axioms Extends.ratio
#print axioms Extends.compare

-- Proposition 2.12. The embedding and restriction of module functors.
#print axioms MixedRankOne.cover_epi
#print axioms MixedRankOne.mono_comparison
#print axioms MixedRankOne.mono_generator
#print axioms MixedRankOne.dominant
#print axioms EmbeddingModel.full
#print axioms RestrictionModel.transitive
#print axioms dual_separator
#print axioms epi_lift_of_independent
#print axioms TransitiveAction.coefficients
#print axioms TransitiveAction.epi_sum
#print axioms TransitiveAction.translate_quotient
#print axioms RelativeSequence.surjective

-- Definition 3.1 and Theorem 3.4.
#print axioms RelativeSequence.kernel
#print axioms RelativeSequence.Normal
#print axioms IsExact
#print axioms Closed
#print axioms closed_of_normal
#print axioms Closed.quotient
#print axioms Extends.normal_iff
#print axioms Extends.dimension
#print axioms Extends.dimension_criterion

-- Theorems 3.6(i)–(ii) and 3.8.
#print axioms BalancedBifunctor.Evaluations.ofGenerators
#print axioms pairing
#print axioms evaluate_bijective
#print axioms contract_bijective
#print axioms RelativeSequence.induction
#print axioms RelativeDeligneTensorProduct.comparison
#print axioms BalancedBifunctor.evaluation
#print axioms BalancedBifunctor.contraction_of_universal
#print axioms closed_of_universal
#print axioms zero_of_pure_tensors
#print axioms transitive_of_separates
#print axioms RelativeSequence.exact_iff
#print axioms Closed.fusion

-- Theorem 4.1. Exactness in dual models and involutivity on the common module.
#print axioms DualModel.dimension
#print axioms DualModel.transitive
#print axioms dual_exact
#print axioms DualModuleCategory.doubleDualIsEquivalenceOfFaithful
#print axioms recover
#print axioms recover_monoidal
#print axioms recover_lineator

-- Proposition 2.16. Algebraic integrality using the regular dual.
#print axioms Extends.realized_ratio
#print axioms Extends.integral_ratio
#print axioms DualModel.regular
#print axioms integral_of_dual

-- Theorem 3.6. Detection by the finite vector dual of induction.
#print axioms vectorRestriction
#print axioms vectorRestriction.extend
#print axioms vectorRestriction.lift
#print axioms vectorRestriction.detect
#print axioms vectorRestriction.probe_finite
#print axioms vectorRestriction.detects_zero
#print axioms BalancedBifunctor.scalarEvaluation_apply
#print axioms BalancedBifunctor.contraction_of_vector
#print axioms vectorRestriction.of_universal
#print axioms transitive_of_detection
#print axioms VectorTest
#print axioms closed_of_vector
#print axioms exact_iff_vector

-- Scalar duality for a rigid finite abelian category.
#print axioms FiniteVectorDual.probe_exact
#print axioms FiniteVectorDual.represent_dual
#print axioms FiniteVectorDual.represent
#print axioms FiniteVectorDual.scalar_ext
#print axioms FiniteVectorDual.scalar_bijective
#print axioms FiniteVectorDual.scalarIso
#print axioms FiniteVectorDual.scalar_exists
#print axioms FiniteVectorDual.scalar_equivalence
#print axioms FiniteVectorDual.scalar_family
#print axioms FiniteVectorDual.scalar_reflects

-- Theorem 3.6. Pulling scalar kernels back between functor categories.
#print axioms BifunctorSubstitution.substitute_full
#print axioms DeligneTensorProduct.finiteRestriction_equivalence
#print axioms FiniteVectorDual.of_kernel
#print axioms FiniteVectorDual.kernel_equivalence
#print axioms FiniteVectorDual.deligneEquivalence
#print axioms FiniteVectorDual.deligneIso
#print axioms BalancedBifunctor.liftedLineator_comm
#print axioms BalancedBifunctor.liftedLineator_natural
#print axioms BalancedBifunctor.liftedLineator_assoc
#print axioms BalancedBifunctor.liftedLineator_unit
#print axioms BalancedBifunctor.liftModuleIso
#print axioms BalancedBifunctor.module_of_balanced
#print axioms BalancedBifunctor.substituteModule_full
#print axioms FiniteVectorDual.moduleEquivalence
#print axioms RelativeSequence.pullback
#print axioms pullbackIso
#print axioms exact_iff_pullback

-- Theorem 3.6. Forward comparison by right extension of scalar kernels.
#print axioms FiniteVectorDual.probeMap_bijective
#print axioms FiniteVectorDual.probes_colimits
#print axioms FiniteVectorDual.dualYoneda_equivalence
#print axioms BalancedBifunctor.forget_reflectsColimitsOfShape
#print axioms BalancedBifunctor.finite_hom
#print axioms leftAdjoint_of_opposite
#print axioms vectorRestriction.probe_colimits
#print axioms vectorRestriction.leftAdjoint
#print axioms vectorRestriction.pure_quotient
#print axioms vectorRestriction.finite_equivalence
#print axioms RelativeSequence.forward
#print axioms forwardAdjunction
#print axioms exact_iff_forward

-- Theorem 3.6. The forward comparison is naturally opposite induction.
#print axioms FiniteVectorDual.probeAdjunction
#print axioms FiniteVectorDual.probeAdjunction_natural
#print axioms vectorRestriction.comparison
#print axioms conjugateRightAdjoint
#print axioms RelativeSequence.ordinaryModel
#print axioms RelativeSequence.moduleModel
#print axioms RelativeSequence.forwardIso
#print axioms RelativeSequence.forwardInduction
#print axioms RelativeSequence.exact_iff_induction

-- Theorem 4.1. Tensor models, evaluation and the dual action from the exterior equivalence.
#print axioms FiniteTensorCategory.ofMonoidalEquivalence
#print axioms FiniteTensorCategory.model
#print axioms FiniteTensorCategory.resize
#print axioms DualModel.locallySmall
#print axioms DualModel.exists_evaluation
#print axioms RightExactModuleFunctor.faithful_evaluation
#print axioms DualModel.mixed
#print axioms LinearAction.along
#print axioms LinearAction.alongIso
#print axioms LinearAction.linearAlong
#print axioms ExteriorModel
#print axioms restrictionAction
#print axioms dual_action

-- Theorem 4.1. Identifying the mixed functor category by a rank-one generator.
#print axioms DeligneTensorProduct.compare_via
#print axioms DeligneTensorProduct.recognize
#print axioms MixedRankOne.Represents
#print axioms MixedRankOne.represents
#print axioms MixedRankOne.represents_post
#print axioms MixedRankOne.Represents.projective
#print axioms MixedRankOne.Represents.separator
#print axioms MixedRankOne.Represents.transport
#print axioms MixedRankOne.Represents.equiv
#print axioms MixedRankOne.choose_rank
#print axioms MixedRankOne.ExteriorAction
#print axioms MixedRankOne.check_rightExact
#print axioms MixedRankOne.ExteriorAction.inclusion
#print axioms MixedRankOne.ExteriorAction.exterior_map
#print axioms MixedRankOne.ExteriorAction.pairing
#print axioms MixedRankOne.ExteriorAction.endEquiv_tmul
#print axioms MixedRankOne.ExteriorAction.comparison
#print axioms ExteriorModel.of_action
#print axioms dual_of_exterior

-- Theorem 4.1. Coherent right translations on the dual product.
#print axioms MixedRankOne.pre
#print axioms MixedRankOne.translations
#print axioms MixedRankOne.translations_monoidal
#print axioms RestrictAction.restriction_monoidal
#print axioms LinearAction.alongLinear
#print axioms Translations.along
#print axioms Translations.translate
#print axioms dualTranslations

-- Regular base change. Construct the embedding and recognize the orbit by its internal end.
#print axioms orbit_full_of_dimension
#print axioms Extends.regular_orbit
#print axioms dualTranslations_slice
#print axioms DualModel.base
#print axioms DualModel.base_linear
#print axioms DualModel.baseIso
#print axioms translates_exact
#print axioms liftTranslations
#print axioms tensor_of_evaluation
#print axioms translation_embedding
#print axioms ExteriorTranslations
#print axioms ExteriorTranslations.extends_action
#print axioms DualModel.regular_equivalence
#print axioms regular_dual_orbit

-- Evaluation, change of presentation and the tensor criterion.
#print axioms tensor_of_exact_evaluation
#print axioms DualModel.evalAction
#print axioms DualModel.evalLinear
#print axioms DualModel.evalTransitive
#print axioms DualModel.tensor_of_intertwiner
#print axioms DualModel.move_transitive
#print axioms DualModel.move
#print axioms DualModel.moveIso

-- Surjectivity under naturality in the module variable alone.
#print axioms surjective_of_translates
#print axioms surjective_of_slice

-- Definition 3.1(ii) and Lemma 3.3(ii)–(iii).
#print axioms CatLib.RelativeSequence.unit_factor
#print axioms CatLib.RelativeSequence.unit_epi
#print axioms CatLib.RelativeSequence.slice_right_adjoint
#print axioms CatLib.RelativeSequence.largest_of_components
#print axioms CatLib.RelativeSequence.exists_largest
#print axioms CatLib.RelativeSequence.onSlice_iff
#print axioms CatLib.RelativeSequence.largest_iff_components
#print axioms CatLib.RelativeSequence.normal_iff_largest
#print axioms CatLib.RelativeSequence.image_of_projective_factors
#print axioms CatLib.RelativeSequence.closed_of_projectives
#print axioms CatLib.RelativeSequence.Extends.normal_iff_projectives

-- Definition 3.1(i), Remark 3.2 and Lemma 3.3(i),(iii).
#print axioms CatLib.RelativeSequence.largest_subobject_of_components
#print axioms CatLib.RelativeSequence.LargestSliceSubobject.projective_factor
#print axioms CatLib.RelativeSequence.NormalAt.of_iso
#print axioms CatLib.RelativeSequence.SubnormalAt.of_iso
#print axioms CatLib.RelativeSequence.NormalAt.dual
#print axioms CatLib.RelativeSequence.SubnormalAt.dual
#print axioms CatLib.RelativeSequence.Extends.subobjects_of_normal
#print axioms CatLib.RelativeSequence.Extends.normal_iff_injectives
#print axioms CatLib.RelativeSequence.Extends.normal_iff_subobjects

-- Subquotient dominance and Theorem 3.4.
#print axioms CatLib.ProjectiveEvaluation.column_extend
#print axioms CatLib.ProjectiveEvaluation.probe_ext
#print axioms CatLib.ProjectiveEvaluation.mono_app
#print axioms CatLib.ProjectiveEvaluation.projective
#print axioms CatLib.ProjectiveEvaluation.dominant
#print axioms CatLib.RelativeSequence.Extends.transitive_of_subquotients
#print axioms CatLib.RelativeSequence.Extends.surjective_iff_dominant
#print axioms CatLib.RelativeSequence.Extends.dominant_dimension_criterion
#print axioms CatLib.RelativeSequence.Extends.exact_iff_dominant_dimension

-- Proposition 2.16 from exterior translations and the resulting index gap.
#print axioms CatLib.RelativeSequence.internalEnd_unit_mono
#print axioms CatLib.RelativeSequence.Extends.realized_ratio_mono
#print axioms CatLib.RelativeSequence.regular_dual_extension
#print axioms CatLib.RelativeSequence.ExteriorTranslations.realize_index
#print axioms CatLib.RelativeSequence.ExteriorTranslations.integral_index
#print axioms CatLib.RelativeSequence.ExteriorTranslations.index_gap
#print axioms CatLib.RelativeSequence.ExteriorTranslations.exact_iff_index_lt_two

-- Regular translations on a Deligne product and the endofunctor model.
#print axioms CatLib.ModuleFunctor.Pointwise.line
#print axioms CatLib.ModuleFunctor.Pointwise.line_fac
#print axioms CatLib.ModuleFunctor.Pointwise.structureOnPoint
#print axioms CatLib.ModuleFunctor.Pointwise.lifted
#print axioms CatLib.ModuleFunctor.Pointwise.isColimit
#print axioms CatLib.ModuleFunctor.Pointwise.hasColimits
#print axioms CatLib.ModuleFunctor.Pointwise.forget_preserves
#print axioms CatLib.RightExactModuleFunctor.createsShape
#print axioms CatLib.RightExactModuleFunctor.evaluation_rightExact
#print axioms CatLib.RestrictAction.orbit_rightExact
#print axioms CatLib.RestrictAction.linear_of_endofunctors
#print axioms CatLib.MixedRankOne.ExteriorAction.transported
#print axioms CatLib.MixedRankOne.ExteriorAction.familyIso
#print axioms CatLib.MixedRankOne.ExteriorAction.ofIso
#print axioms CatLib.RelativeSequence.exterior_of_slice
#print axioms CatLib.RelativeSequence.regularSlice
#print axioms CatLib.RelativeSequence.endTranslations
#print axioms CatLib.RelativeSequence.endTranslations_monoidal
#print axioms CatLib.RelativeSequence.exterior_of_endofunctors
#print axioms CatLib.RelativeSequence.ExteriorRight.act
#print axioms CatLib.RelativeSequence.ExteriorRight.rex
#print axioms CatLib.RelativeSequence.ExteriorRight.comp
#print axioms CatLib.RelativeSequence.ExteriorRight.comp_map
#print axioms CatLib.RelativeSequence.ExteriorRight.comp_param
#print axioms CatLib.RelativeSequence.ExteriorRight.unit
#print axioms CatLib.RelativeSequence.ExteriorRight.mul
#print axioms CatLib.RelativeSequence.ExteriorRight.unit_app
#print axioms CatLib.RelativeSequence.ExteriorRight.mul_app
#print axioms CatLib.RelativeSequence.ExteriorRight.natural_left
#print axioms CatLib.RelativeSequence.ExteriorRight.natural_right
#print axioms CatLib.RelativeSequence.ExteriorRight.pentagon
#print axioms CatLib.RelativeSequence.ExteriorRight.left_unit
#print axioms CatLib.RelativeSequence.ExteriorRight.right_unit
#print axioms CatLib.RelativeSequence.ExteriorRight.act_monoidal
#print axioms CatLib.RelativeSequence.ExteriorRight.rightAction
#print axioms CatLib.RelativeSequence.ExteriorRight.linear
#print axioms CatLib.RelativeSequence.ExteriorRight.additive
#print axioms CatLib.RelativeSequence.ExteriorRight.sliceComp
#print axioms CatLib.RelativeSequence.ExteriorRight.sliceIso
#print axioms CatLib.RelativeSequence.ExteriorRight.canonical

-- Free module categories, restriction to the slice and the original dominance test.
#print axioms CatLib.DeligneTensorProduct.change
#print axioms CatLib.DeligneTensorProduct.extendIsoTo
#print axioms CatLib.DeligneTensorProduct.extendIsoTo_app
#print axioms CatLib.FreeModulePresentation.pair
#print axioms CatLib.FreeModulePresentation.IsFree
#print axioms CatLib.FreeModulePresentation.IsFree.product
#print axioms CatLib.FreeModulePresentation.IsFree.slice
#print axioms CatLib.FreeModulePresentation.pair_rex
#print axioms CatLib.FreeModulePresentation.pair_map
#print axioms CatLib.FreeModulePresentation.onPairs
#print axioms CatLib.FreeModulePresentation.IsFree.hasLineator
#print axioms CatLib.FreeModulePresentation.IsFree.restrict
#print axioms CatLib.FreeModulePresentation.atUnit
#print axioms CatLib.FreeModulePresentation.IsFree.essSurj
#print axioms CatLib.FreeModulePresentation.line_map
#print axioms CatLib.FreeModulePresentation.spread
#print axioms CatLib.FreeModulePresentation.atSlice
#print axioms CatLib.FreeModulePresentation.atPair
#print axioms CatLib.FreeModulePresentation.IsFree.equivariant
#print axioms CatLib.FreeModulePresentation.IsFree.full
#print axioms CatLib.FreeModulePresentation.IsFree.faithful
#print axioms CatLib.FreeModulePresentation.IsFree.equivalence
#print axioms CatLib.RelativeSequence.ExteriorRight.regular_rex
#print axioms CatLib.RelativeSequence.ExteriorRight.orbit_rex
#print axioms CatLib.RelativeSequence.ExteriorRight.free
#print axioms CatLib.RelativeSequence.ExteriorRight.restriction
#print axioms CatLib.RelativeSequence.ExteriorRight.restriction_equivalence
#print axioms CatLib.RelativeSequence.ExteriorRight.dominant_iff
#print axioms CatLib.RelativeSequence.ExteriorRight.restriction_linear
#print axioms CatLib.RelativeSequence.ExteriorRight.exactness

-- The target C ⊠ End(M), composition of exterior pairs and finiteness of Rex.
#print axioms CatLib.abelianOfConservativeRightAdjoint
#print axioms CatLib.ProjectiveEvaluation.ev
#print axioms CatLib.ProjectiveEvaluation.ev_colimits
#print axioms CatLib.ProjectiveEvaluation.yoneda
#print axioms CatLib.ProjectiveEvaluation.yoneda_natural
#print axioms CatLib.ProjectiveEvaluation.free
#print axioms CatLib.ProjectiveEvaluation.adj
#print axioms CatLib.ProjectiveEvaluation.generates
#print axioms CatLib.ProjectiveEvaluation.faithful
#print axioms CatLib.ProjectiveEvaluation.reflects
#print axioms CatLib.ProjectiveEvaluation.ev_additive
#print axioms CatLib.ProjectiveEvaluation.ev_linear
#print axioms CatLib.ProjectiveEvaluation.probe_separator
#print axioms CatLib.ProjectiveEvaluation.locallySmall
#print axioms CatLib.ProjectiveEvaluation.abelian
#print axioms CatLib.ProjectiveEvaluation.finiteAbelian
#print axioms CatLib.ProjectiveEvaluation.postIso
#print axioms CatLib.ProjectiveEvaluation.postIso_column
#print axioms CatLib.ProjectiveEvaluation.vector
#print axioms CatLib.ProjectiveEvaluation.probeEquiv
#print axioms CatLib.ProjectiveEvaluation.vector_post
#print axioms CatLib.RexExterior.exterior
#print axioms CatLib.RexExterior.pointwise
#print axioms CatLib.RexExterior.pairing
#print axioms CatLib.RexExterior.inclusion
#print axioms CatLib.RexExterior.onProbe
#print axioms CatLib.RexExterior.vector_pair
#print axioms CatLib.RexExterior.endEquiv
#print axioms CatLib.RexExterior.endEquiv_tmul
#print axioms CatLib.RexExterior.comparison
#print axioms CatLib.RexExterior.model
#print axioms CatLib.RelativeSequence.ExteriorRight.deligneTarget
#print axioms CatLib.RelativeSequence.ExteriorRight.exists_target
#print axioms CatLib.RelativeSequence.ExteriorRight.includeAt
#print axioms CatLib.RelativeSequence.ExteriorRight.evaluatePair
#print axioms CatLib.RelativeSequence.ExteriorRight.target_pairs

-- Section 2.8 and the unit-slice description of the kernel.
#print axioms CatLib.RelativeSequence.ExteriorRight.functor_exact
#print axioms CatLib.RelativeSequence.ExteriorRight.exact_of_monoidal
#print axioms CatLib.RelativeSequence.ExteriorRight.slice_iff

-- Free relative Deligne products, their balanced transformations and endofunctors.
#print axioms CatLib.RelativeDeligneTensorProduct.pairProduct_monoidal
#print axioms CatLib.RelativeDeligneTensorProduct.firstEnd
#print axioms CatLib.RelativeDeligneTensorProduct.secondEnd
#print axioms CatLib.RelativeDeligneTensorProduct.firstIso
#print axioms CatLib.RelativeDeligneTensorProduct.secondIso
#print axioms CatLib.FreeBalanced.pure
#print axioms CatLib.FreeBalanced.Free
#print axioms CatLib.FreeBalanced.Free.prod
#print axioms CatLib.FreeBalanced.acting
#print axioms CatLib.FreeBalanced.onPairs
#print axioms CatLib.FreeBalanced.onPairs_rex
#print axioms CatLib.FreeBalanced.family
#print axioms CatLib.FreeBalanced.rex
#print axioms CatLib.FreeBalanced.rex_flip
#print axioms CatLib.FreeBalanced.cmp
#print axioms CatLib.FreeBalanced.cmp_map
#print axioms CatLib.FreeBalanced.cmp_param
#print axioms CatLib.FreeBalanced.pureBal
#print axioms CatLib.FreeBalanced.bal
#print axioms CatLib.FreeBalanced.bal_app
#print axioms CatLib.FreeBalanced.bal_nat
#print axioms CatLib.FreeBalanced.bal_param
#print axioms CatLib.FreeBalanced.bal_second
#print axioms CatLib.FreeBalanced.bal_unit
#print axioms CatLib.FreeBalanced.bal_assoc
#print axioms CatLib.FreeBalanced.pair
#print axioms CatLib.FreeBalanced.pair_map
#print axioms CatLib.FreeBalanced.balanced
#print axioms CatLib.FreeBalanced.tensor
#print axioms CatLib.FreeBalanced.slice_nat
#print axioms CatLib.FreeBalanced.pureMap
#print axioms CatLib.FreeBalanced.extend
#print axioms CatLib.FreeBalanced.extend_app
#print axioms CatLib.FreeBalanced.extend_second
#print axioms CatLib.FreeBalanced.extend_first
#print axioms CatLib.FreeBalanced.extendNat
#print axioms CatLib.FreeBalanced.extend_unit
#print axioms CatLib.FreeBalanced.balanceMap
#print axioms CatLib.FreeBalanced.extend_comm
#print axioms CatLib.FreeBalanced.extendBalanced
#print axioms CatLib.FreeBalanced.determined
#print axioms CatLib.FreeBalanced.rex_slice
#print axioms CatLib.FreeBalanced.restrict
#print axioms CatLib.FreeBalanced.restrict_faithful
#print axioms CatLib.FreeBalanced.restrict_full
#print axioms CatLib.FreeBalanced.universal
#print axioms CatLib.FreeBalanced.atUnit
#print axioms CatLib.FreeBalanced.atUnit_app
#print axioms CatLib.FreeBalanced.unitIso
#print axioms CatLib.FreeBalanced.relative

-- Recovery of the action and coherent translations from Definition 3.1(ii).
#print axioms CatLib.StableImage.Stable
#print axioms CatLib.StableImage.closed
#print axioms CatLib.StableImage.action
#print axioms CatLib.StableImage.inclusion
#print axioms CatLib.StableImage.linear
#print axioms CatLib.RelativeSequence.slice_full
#print axioms CatLib.RelativeSequence.slice_faithful
#print axioms CatLib.RelativeSequence.stable
#print axioms CatLib.RelativeSequence.kernelAction
#print axioms CatLib.RelativeSequence.kernelSlice
#print axioms CatLib.RelativeSequence.kernelLinear
#print axioms CatLib.RelativeSequence.of_kernel

-- Base change to an arbitrary exact indecomposable left module.
#print axioms CatLib.RelativeDeligneTensorProduct.firstFunctor
#print axioms CatLib.RelativeDeligneTensorProduct.firstAction
#print axioms CatLib.RelativeDeligneTensorProduct.firstPoint
#print axioms CatLib.RelativeDeligneTensorProduct.firstPoint_left
#print axioms CatLib.RelativeDeligneTensorProduct.firstPoint_right
#print axioms CatLib.RelativeDeligneTensorProduct.first_rex
#print axioms CatLib.RelativeDeligneTensorProduct.orbitIso
#print axioms CatLib.RelativeDeligneTensorProduct.firstPoint_unit
#print axioms CatLib.RelativeDeligneTensorProduct.firstTensor_app
#print axioms CatLib.RelativeDeligneTensorProduct.firstPoint_mul
#print axioms CatLib.RelativeDeligneTensorProduct.firstLinear
#print axioms CatLib.RelativeDeligneTensorProduct.firstFamily
#print axioms CatLib.RelativeSequence.ExteriorRight.regularRight
#print axioms CatLib.RelativeSequence.ExteriorRight.regularFree
#print axioms CatLib.RelativeSequence.ExteriorRight.regularRex
#print axioms CatLib.RelativeSequence.ExteriorRight.base
#print axioms CatLib.RelativeSequence.ExteriorRight.basePair
#print axioms CatLib.RelativeSequence.ExteriorRight.baseChange
#print axioms CatLib.RelativeSequence.ExteriorRight.unitBase
#print axioms CatLib.RelativeSequence.ExteriorRight.base_rex
#print axioms CatLib.RelativeSequence.ExteriorRight.base_linear
#print axioms CatLib.RelativeSequence.ExteriorRight.ofFamily
#print axioms CatLib.RelativeSequence.ExteriorRight.baseExterior
#print axioms CatLib.RelativeSequence.general_base_change

-- Construction and fullness of the induced tensor embedding.
#print axioms CatLib.RelativeDeligneTensorProduct.firstSecond
#print axioms CatLib.RelativeDeligneTensorProduct.secondFirst
#print axioms CatLib.RelativeDeligneTensorProduct.firstSecond_app
#print axioms CatLib.RelativeDeligneTensorProduct.secondFirst_app
#print axioms CatLib.RelativeDeligneTensorProduct.interchange
#print axioms CatLib.RelativeDeligneTensorProduct.interchange_app
#print axioms CatLib.RelativeDeligneTensorProduct.second_naturality
#print axioms CatLib.RelativeDeligneTensorProduct.second_first
#print axioms CatLib.RelativeDeligneTensorProduct.second_map
#print axioms CatLib.RelativeDeligneTensorProduct.second_rex
#print axioms CatLib.RelativeDeligneTensorProduct.cross_nat
#print axioms CatLib.RelativeDeligneTensorProduct.cross_left
#print axioms CatLib.RelativeDeligneTensorProduct.cross_unit
#print axioms CatLib.RelativeDeligneTensorProduct.cross_mul
#print axioms CatLib.RelativeDeligneTensorProduct.secondLinear
#print axioms CatLib.RelativeDeligneTensorProduct.cross_right
#print axioms CatLib.RelativeDeligneTensorProduct.secondLift
#print axioms CatLib.RelativeDeligneTensorProduct.secondTensor_app
#print axioms CatLib.RelativeDeligneTensorProduct.secondUnit_app
#print axioms CatLib.RelativeDeligneTensorProduct.cross_one
#print axioms CatLib.RelativeDeligneTensorProduct.cross_pair
#print axioms CatLib.RelativeDeligneTensorProduct.secondMonoidal
#print axioms CatLib.RelativeDeligneTensorProduct.component
#print axioms CatLib.RelativeDeligneTensorProduct.component_app
#print axioms CatLib.RelativeDeligneTensorProduct.component_nat
#print axioms CatLib.RelativeDeligneTensorProduct.component_first
#print axioms CatLib.RelativeDeligneTensorProduct.component_action
#print axioms CatLib.RelativeDeligneTensorProduct.component_generated
#print axioms CatLib.RelativeDeligneTensorProduct.second_balance
#print axioms CatLib.RelativeDeligneTensorProduct.component_balance
#print axioms CatLib.RelativeDeligneTensorProduct.recover
#print axioms CatLib.RelativeDeligneTensorProduct.recover_app
#print axioms CatLib.RelativeDeligneTensorProduct.recover_comm
#print axioms CatLib.RelativeDeligneTensorProduct.secondLift_full
#print axioms CatLib.RelativeSequence.ExteriorRight.secondSlice
#print axioms CatLib.RelativeSequence.ExteriorRight.secondSlice_ff
#print axioms CatLib.RelativeSequence.ExteriorRight.second_full
#print axioms CatLib.RelativeSequence.ExteriorRight.dual_embedding

-- General duality from Definition 3.1(ii), including the dual slice lineator.
#print axioms CatLib.RelativeDeligneTensorProduct.sliceFamily
#print axioms CatLib.RelativeDeligneTensorProduct.sliceMap
#print axioms CatLib.RelativeDeligneTensorProduct.mixedSlice
#print axioms CatLib.RelativeDeligneTensorProduct.mixedLinear
#print axioms CategoryTheory.NatTrans.IsMonoidal.app_unit_comp_η
#print axioms CategoryTheory.NatTrans.IsMonoidal.app_tensor_comp_δ
#print axioms CatLib.RestrictAction.nested_assoc
#print axioms CatLib.RestrictAction.nested_unit
#print axioms CatLib.RestrictAction.tensor_act
#print axioms CatLib.RestrictAction.square_assoc
#print axioms CatLib.RestrictAction.square
#print axioms CatLib.RelativeSequence.ExteriorRight.ofFamilyIso
#print axioms CatLib.RelativeSequence.ExteriorRight.mixed_lineator
#print axioms CatLib.RelativeSequence.transportSlice
#print axioms CatLib.RelativeSequence.dual_slice
#print axioms CatLib.RelativeSequence.general_duality
#print axioms CatLib.RelativeSequence.exists_general_duality
#print axioms CatLib.RelativeSequence.dualTranslations_model
#print axioms CatLib.RelativeSequence.dual_exact_of_full

-- Reconstruction of the dual tensor quotient, with the module actions fixed.
#print axioms CatLib.RelativeSequence.translationFamily
#print axioms CatLib.RelativeSequence.JointTranslations
#print axioms CatLib.RelativeSequence.JointTranslations.weak
#print axioms CatLib.RelativeSequence.JointTranslations.along
#print axioms CatLib.RelativeSequence.translationFamilyIso
#print axioms CatLib.RelativeSequence.ExteriorRight.translationComparison
#print axioms CatLib.RelativeSequence.ExteriorRight.fromTranslations
#print axioms CatLib.RelativeSequence.ExteriorRight.fromTranslations_monoidal
#print axioms CatLib.RelativeSequence.ExteriorRight.fromTranslations_linear
#print axioms CatLib.RestrictAction.reconstruct
#print axioms CatLib.RestrictAction.monoidal_equal
#print axioms CatLib.RelativeSequence.ExteriorRight.translation_evaluation
#print axioms CatLib.RelativeSequence.ExteriorRight.fromTranslations_exact
#print axioms CatLib.RelativeSequence.ExteriorRight.HasQuotient
#print axioms CatLib.RelativeSequence.ExteriorRight.hasQuotient
#print axioms CatLib.RelativeSequence.dual_of_quotient
#print axioms CatLib.RelativeSequence.dualTranslations_joint
#print axioms CatLib.RelativeSequence.dual_slice_joint
#print axioms CatLib.RelativeSequence.marked_duality
#print axioms CatLib.RelativeSequence.ExteriorRight.rightComparisonOfAction

-- Extension classes and the comparison of dual restrictions.
#print axioms CatLib.RelativeSequence.Extension.mk
#print axioms CatLib.RelativeSequence.Extension.constraint
#print axioms CatLib.RelativeSequence.Extension.Equivalent
#print axioms CatLib.RelativeSequence.ExtensionClasses
#print axioms CatLib.RelativeSequence.representative
#print axioms CatLib.RelativeSequence.Extension.hasQuotient
#print axioms CatLib.IdentityLineator.Comparison.symm
#print axioms CatLib.IdentityLineator.Comparison.symm_iso
#print axioms CatLib.IdentityLineator.cancel
#print axioms CatLib.IdentityLineator.comparisonEquivalence
#print axioms CatLib.IdentityLineator.mapExact_equivalence
#print axioms CatLib.IdentityLineator.ofMonoidalLax
#print axioms CatLib.IdentityLineator.ofMonoidal
#print axioms CatLib.RestrictAction.triangle
#print axioms CatLib.RestrictAction.triangleDual
#print axioms CatLib.RestrictAction.triangleDual_monoidal
#print axioms CatLib.RestrictAction.triangleDual_equivalence
#print axioms CatLib.RestrictAction.triangleDual_lineator
#print axioms CatLib.RestrictAction.triangleDualIso
#print axioms CatLib.RestrictAction.triangleDualIso_monoidal
#print axioms CatLib.RelativeSequence.dual_on

-- Extension and comparison of endofunctors across the marked slice.
#print axioms CatLib.RelativeSequence.markedSlice
#print axioms CatLib.RelativeSequence.marked_orbit
#print axioms CatLib.ExtensionLift.orbit
#print axioms CatLib.ExtensionLift.lift
#print axioms CatLib.ExtensionLift.comparison
#print axioms CatLib.ExtensionLift.atSlice
#print axioms CatLib.ExtensionLift.hom_ext
#print axioms CatLib.ExtensionLift.unit
#print axioms CatLib.ExtensionLift.mul
#print axioms CatLib.ExtensionLift.unit_app
#print axioms CatLib.ExtensionLift.mul_app
#print axioms CatLib.ExtensionLift.natural
#print axioms CatLib.ExtensionLift.natural_obj
#print axioms CatLib.ExtensionLift.monoidal
#print axioms CatLib.ExtensionLift.underlying
#print axioms CatLib.ExtensionLift.unique
#print axioms CatLib.ExtensionLift.lineator_square
#print axioms CatLib.ExtensionLift.transport_square
#print axioms CatLib.ExtensionLift.marked
#print axioms CatLib.ExtensionLift.square

-- Induced modules and equivariant restriction.
#print axioms CatLib.InducedModule.paired
#print axioms CatLib.InducedModule.constraint
#print axioms CatLib.InducedModule.balance
#print axioms CatLib.InducedModule.shifted
#print axioms CatLib.InducedModule.shifted_balance
#print axioms CatLib.InducedModule.underlyingIso
#print axioms CatLib.InducedModule.shifted_naturality
#print axioms CatLib.InducedModule.pairIso
#print axioms CatLib.InducedModule.ext
#print axioms CatLib.InducedModule.linear
#print axioms CatLib.InducedModule.atUnit
#print axioms CatLib.InducedModule.atUnit_app
#print axioms CatLib.InducedModule.left_unit
#print axioms CatLib.InducedModule.atUnit_balanced
#print axioms CatLib.InducedModule.atUnit_action
#print axioms CatLib.InducedModule.atUnit_linear
#print axioms CatLib.InducedModule.restriction
#print axioms CatLib.InducedModule.pairingIso
#print axioms CatLib.InducedModule.spreadBalanced
#print axioms CatLib.InducedModule.spread_app
#print axioms CatLib.InducedModule.equivariant
#print axioms CatLib.InducedModule.full
#print axioms CatLib.InducedModule.faithful
#print axioms CatLib.InducedModule.essSurj
#print axioms CatLib.InducedModule.equivalence
#print axioms CatLib.RelativeSequence.marked_restriction

-- Definition 3.1(ii) and marked extensions.
#print axioms CatLib.RelativeSequence.Extension.ofSequence
#print axioms CatLib.RelativeSequence.Extension.conditions

-- Theorem 3.6 and the obstruction to the printed final actions.
#print axioms CatLib.RelativeSequence.ActionObstruction.two_nonunits
#print axioms CatLib.RelativeSequence.ActionObstruction.not_full
#print axioms CatLib.Semisimple.faithful_on_simples
#print axioms CatLib.DeligneTensorProduct.faithful_on_pairs
#print axioms CatLib.RelativeSequence.ActionObstruction.post_full
#print axioms CatLib.RelativeSequence.ActionObstruction.post_not_equivalence
#print axioms CatLib.RelativeSequence.ActionObstruction.regular_not_equivalence
#print axioms CatLib.RelativeSequence.ActionObstruction.action_nonzero
#print axioms CatLib.RelativeSequence.ActionObstruction.action_faithful
#print axioms CatLib.RelativeSequence.ActionObstruction.exterior_action_faithful
#print axioms CatLib.RelativeSequence.ActionObstruction.kernelFunctor
#print axioms CatLib.RelativeSequence.ActionObstruction.Obstructed
#print axioms CatLib.RelativeSequence.ActionObstruction.obstructed
#print axioms CatLib.RelativeDeligneTensorProduct.atUnit_equivalence
#print axioms CatLib.RelativeDeligneTensorProduct.atUnit_square
#print axioms CatLib.RelativeSequence.ActionObstruction.tensor_not_equivalence
#print axioms CatLib.RelativeSequence.ActionObstruction.rex_not_equivalence
#print axioms CatLib.RelativeSequence.ActionObstruction.Distinguishes
#print axioms CatLib.RelativeSequence.ActionObstruction.regular_separates
#print axioms CatLib.RelativeSequence.ActionObstruction.whole_kernel
#print axioms CatLib.RelativeSequence.ActionObstruction.parity

-- The two natural isomorphisms fail for the regular example.
#print axioms CatLib.RelativeSequence.ActionObstruction.Distinguishes.no_action_iso
#print axioms CatLib.RelativeSequence.ActionObstruction.Distinguishes.no_action_induction

-- Proposition 4.2. Transposition of marked kernel embeddings.
#print axioms CatLib.ExtensionLift.unique_over
#print axioms CatLib.RelativeSequence.DualModel.transpose
#print axioms CatLib.RelativeSequence.DualModel.restricted_action
#print axioms CatLib.RelativeSequence.DualModel.transpose_action
#print axioms CatLib.ExtensionLift.Interchange
#print axioms CatLib.ExtensionLift.interchange_flip
#print axioms CatLib.ExtensionLift.interchange_of_lift
#print axioms CatLib.ExtensionLift.transpose_lift

-- Proposition 4.2. Monoidal recovery of the quotient on the common module.
#print axioms CatLib.IdentityLineator.right_of_square
#print axioms CatLib.IdentityLineator.transpose_pull_map
#print axioms CatLib.IdentityLineator.transpose_pull

-- Proposition 4.2(ii) via classification by factorizations with fixed dual endpoints.
#print axioms CatLib.RelativeSequence.ExteriorRight.pair_of_right
#print axioms CatLib.FiniteFactorization.firstFactor_equivalence
#print axioms CatLib.FiniteFactorization.partner
#print axioms CatLib.FiniteFactorization.partner_cancel
#print axioms CatLib.FiniteFactorization.partner_square
#print axioms CatLib.FiniteFactorization.Induced.RepresentsAt
#print axioms CatLib.FiniteFactorization.betaAt
#print axioms CatLib.FiniteFactorization.Induced.RepresentsAt.beta_eq
#print axioms CatLib.RelativeSequence.Extension.IsForward.recover
#print axioms CatLib.RelativeSequence.Extension.reverseClasses
#print axioms CatLib.RelativeSequence.Extension.reverse_alpha
#print axioms CatLib.RelativeSequence.DualModel.transposeAlong
#print axioms CatLib.RelativeSequence.DualModel.transposeAlong_map
#print axioms CatLib.ExtensionLift.transpose_lift_along
#print axioms CatLib.IdentityLineator.quotient_lineator
#print axioms CatLib.IdentityLineator.recover_translation_map
#print axioms CatLib.IdentityLineator.recover_translations
#print axioms CatLib.FiniteFactorization.Diagram.IsReverse.recover
#print axioms CatLib.FiniteFactorization.alpha_beta
#print axioms CatLib.FiniteFactorization.betaAt_injective
#print axioms CatLib.RelativeSequence.DualModel.oppositeEndpoint
#print axioms CatLib.RelativeSequence.Extension.factorizationEquiv
#print axioms CatLib.RelativeSequence.Extension.commonDual
#print axioms CatLib.RelativeSequence.Extension.regularKernel

-- Proposition 4.2(i), corresponding modules and the full disjoint union.
#print axioms CatLib.RestrictAction.round
#print axioms CatLib.RelativeSequence.DualModel.Sends
#print axioms CatLib.RelativeSequence.DualModel.witness
#print axioms CatLib.RelativeSequence.DualModel.ofWitness
#print axioms CatLib.RelativeSequence.DualModel.common_witness
#print axioms CatLib.RelativeSequence.Extension.morita_classes
#print axioms CatLib.RelativeSequence.Extension.commonDual_apply
#print axioms CatLib.RelativeSequence.Extension.commonDual_refl
#print axioms CatLib.RelativeSequence.Extension.commonDual_trans
#print axioms CatLib.RelativeSequence.KernelModule
#print axioms CatLib.RelativeSequence.KernelModule.setoid
#print axioms CatLib.RelativeSequence.KernelModule.Index
#print axioms CatLib.RelativeSequence.KernelModule.classOf
#print axioms CatLib.RelativeSequence.KernelModule.class_eq
#print axioms CatLib.RelativeSequence.KernelModule.exact
#print axioms CatLib.RelativeSequence.KernelModule.Product
#print axioms CatLib.RelativeSequence.KernelModule.product
#print axioms CatLib.RelativeSequence.KernelModule.Total
#print axioms CatLib.RelativeSequence.KernelModule.sends_of_class
#print axioms CatLib.RelativeSequence.KernelModule.class_iff
#print axioms CatLib.RelativeSequence.KernelModule.image_exists
#print axioms CatLib.RelativeSequence.KernelModule.preimage_exists
#print axioms CatLib.RelativeSequence.KernelModule.indexMap
#print axioms CatLib.RelativeSequence.KernelModule.index_sends
#print axioms CatLib.RelativeSequence.KernelModule.index_bijective
#print axioms CatLib.RelativeSequence.KernelModule.indexEquiv
#print axioms CatLib.RelativeSequence.KernelModule.totalEquiv
#print axioms CatLib.RelativeSequence.KernelModule.totalEquiv_index

-- Section 4.2, exchanging endpoints in factorization coordinates.
#print axioms CatLib.FiniteFactorization.Diagram.swappedFirst
#print axioms CatLib.FiniteFactorization.Diagram.swapped_exact
#print axioms CatLib.FiniteFactorization.Diagram.swapTensor
#print axioms CatLib.FiniteFactorization.Diagram.Equivalent.swapTensor
#print axioms CatLib.FiniteFactorization.Diagram.swapTensor_twice
#print axioms CatLib.FiniteFactorization.swapTensorEquiv
#print axioms CatLib.RelativeSequence.Extension.exchange
#print axioms CatLib.RelativeSequence.Extension.exchange_factorization
#print axioms CatLib.RelativeSequence.Extension.exchange_symm
#print axioms CatLib.RelativeSequence.Extension.exchange_twice
#print axioms CatLib.RelativeSequence.Extension.exchange_trans
#print axioms CatLib.RelativeSequence.Extension.exchangeAt

-- The family of module functors defined by the balanced product in (8).
#print axioms CatLib.RelativeDeligneTensorProduct.balancedFamily
#print axioms CatLib.RelativeDeligneTensorProduct.first_balance
#print axioms CatLib.RelativeDeligneTensorProduct.translations
#print axioms CatLib.RelativeDeligneTensorProduct.familyBalance
#print axioms CatLib.RelativeDeligneTensorProduct.balancedLinear
#print axioms CatLib.RelativeDeligneTensorProduct.familySecond
#print axioms CatLib.RelativeDeligneTensorProduct.familyModule
#print axioms CatLib.RelativeDeligneTensorProduct.familyInterchange
#print axioms CatLib.RelativeDeligneTensorProduct.familyPostLinear
#print axioms CatLib.RelativeDeligneTensorProduct.family_rightExact

-- The two-variable comparison on the entire relative product.
#print axioms CatLib.ExtensionLift.restrictPair
#print axioms CatLib.ExtensionLift.restrictPair_app
#print axioms CatLib.ExtensionLift.restrictPair_natural
#print axioms CatLib.ExtensionLift.pair
#print axioms CatLib.ExtensionLift.pairIso
#print axioms CatLib.ExtensionLift.pairCongr
#print axioms CatLib.RelativeSequence.mixedPair
#print axioms CatLib.RelativeSequence.Extension.balanced_pair

-- Section 4.2, realization of the exchange on the balanced module.
#print axioms CatLib.FiniteFactorization.firstFactor_identity
#print axioms CatLib.FiniteFactorization.regular_square
#print axioms CatLib.FiniteFactorization.Diagram.exchangeTranslations
#print axioms CatLib.FiniteFactorization.Diagram.exchangePair
#print axioms CatLib.FiniteFactorization.Induced.sliceAlong
#print axioms CatLib.FiniteFactorization.Induced.along
#print axioms CatLib.FiniteFactorization.Induced.exists_reverse
#print axioms CatLib.separator_of_simple_quotients
#print axioms CatLib.translate_separator
#print axioms CatLib.transitive_of_reachable
#print axioms CatLib.TransitiveAction.transport
#print axioms CatLib.RelativeSequence.DualModel.precomposition_transitive
#print axioms CatLib.RelativeSequence.Extension.IsForward.exchange_model
#print axioms CatLib.RelativeSequence.Extension.IsForward.exchange_induced
#print axioms CatLib.RelativeSequence.Extension.IsForward.exchange_eq
#print axioms CatLib.RelativeSequence.Extension.IsForward.exchange_representative

-- Section 4.2, comparison with dual restriction in (8).
#print axioms CatLib.RelativeSequence.DualModel.postcomposition_dual
#print axioms CatLib.RelativeSequence.Extension.exchange_restriction

-- Section 4.2, monoidal identification of the inclusion in the same model.
#print axioms CatLib.SliceAction.changeSlice
#print axioms CatLib.SliceAction.transportIso
#print axioms CatLib.SliceAction.transportIso_app
#print axioms CatLib.SliceAction.transport
#print axioms CatLib.SliceAction.identifies_lift
#print axioms CatLib.SliceAction.restrict
#print axioms CatLib.SliceAction.lift_along
#print axioms CatLib.RelativeDeligneTensorProduct.familySliceAction
#print axioms CatLib.RelativeSequence.DualModel.marked_postcomposition

-- The algebra of the unit slice presents the induced module.
#print axioms CatLib.RelativeSequence.evaluate_one
#print axioms CatLib.RelativeSequence.evaluate_mul
#print axioms CatLib.RelativeSequence.slice_end
#print axioms CatLib.RelativeSequence.slice_modules
#print axioms CatLib.RelativeSequence.Extension.modules

-- Proposition 2.14 and Question 2.15 for arbitrary tensor inclusions.
#print axioms CatLib.RightModules.exists_semisimple_regular
#print axioms CatLib.RightModules.semisimple_map_regular
#print axioms CatLib.RightModules.exact_of_semisimple_regular
#print axioms CatLib.InducedModule.reverseModule
#print axioms CatLib.InducedModule.imageEquivalence
#print axioms CatLib.InducedModule.ofFlip
#print axioms CatLib.InducedModule.imageSlice
#print axioms CatLib.InducedModule.reverseProduct
#print axioms CatLib.InducedModule.pairComparison
#print axioms CatLib.InducedModule.imageProduct
#print axioms CatLib.InducedModule.inducedSlice
#print axioms CatLib.InducedModule.universal
#print axioms CatLib.InducedModule.exists_exact
#print axioms CatLib.InducedModule.exact

-- Proposition 2.16 directly on the Deligne product in (5).
#print axioms CatLib.RelativeSequence.ExteriorRight.subAction
#print axioms CatLib.RelativeSequence.ExteriorRight.subLinear
#print axioms CatLib.RelativeSequence.ExteriorRight.into_slice
#print axioms CatLib.RelativeSequence.ExteriorRight.deligne_index

-- Theorems 2.9 and 2.11, corrected Proposition 2.10 and its index-two counterexample.
#print axioms CatLib.ProjectiveEvaluation.columns
#print axioms CatLib.ProjectiveEvaluation.coproduct
#print axioms CatLib.ProjectiveEvaluation.projective_of_exact
#print axioms CatLib.RelativeSequence.Extends.projective_image
#print axioms CatLib.RelativeSequence.ExteriorRight.deligne_projective
#print axioms CatLib.ModuleWeight.Normalized
#print axioms CatLib.ModuleWeight.exists_normalized
#print axioms CatLib.ModuleWeight.Normalized.internal_dim
#print axioms CatLib.ModuleWeight.Normalized.unique
#print axioms CatLib.RelativeSequence.Extends.slice_dimension_sq
#print axioms CatLib.RelativeSequence.Extends.regular_coefficient
#print axioms CatLib.RelativeSequence.Extends.printed_coefficient_iff
#print axioms CatLib.RelativeSequence.regular_entry
#print axioms CatLib.RelativeSequence.Extends.regular_image
#print axioms CatLib.RelativeSequence.Extends.regular_image_eq
#print axioms CatLib.RelativeSequence.Extends.unit_summand
#print axioms CatLib.RelativeSequence.ScaleFailure
#print axioms CatLib.RelativeSequence.ScaleFailure.of_ordinary
#print axioms CatLib.RelativeSequence.ScaleFailure.of_hopf
#print axioms CatLib.RelativeSequence.ScaleFailure.two

-- Section 2.7, equation (4) and the nonzero proviso for Proposition 2.7.
#print axioms CatLib.ModuleWeight.Positive.dual_dimension
#print axioms CatLib.Bimodule.carrier_positive
#print axioms CatLib.Bimodule.regular_represents
#print axioms CatLib.Bimodule.carrier_scale
#print axioms CatLib.Bimodule.asDual
#print axioms CatLib.Bimodule.carrier_dimension
#print axioms CatLib.Bimodule.integral_ratio
#print axioms CatLib.Bimodule.zero_ratio

-- Lemma 2.8 in the nonrigid target.
#print axioms CatLib.projective_tensor_of_pairings
#print axioms CatLib.projective_tensor_image
