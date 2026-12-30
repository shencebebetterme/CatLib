/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 12:29:29 +08:00
-/
module

public import CatLib.TensorCategory.RelativeSequence
public import CatLib.TensorCategory.RelativeSequence.DualRatio
public import CatLib.TensorCategory.RelativeSequence.VectorCriterion
public import CatLib.TensorCategory.ScalarEquivalence
public import CatLib.TensorCategory.RelativeSequence.FunctorCriterion
public import CatLib.TensorCategory.RelativeSequence.ForwardComparison
public import CatLib.TensorCategory.RelativeSequence.InductionComparison
public import CatLib.TensorCategory.RelativeSequence.RestrictionAction
public import CatLib.TensorCategory.RelativeSequence.ExteriorModel
public import CatLib.TensorCategory.RelativeSequence.DualTranslations
public import CatLib.TensorCategory.RelativeSequence.RegularDualOrbit
public import CatLib.TensorCategory.RelativeSequence.DualTransport
public import CatLib.TensorCategory.RelativeSequence.SliceExactness
public import CatLib.TensorCategory.RelativeSequence.NormalQuotient
public import CatLib.TensorCategory.RelativeSequence.NormalSubobject
public import CatLib.TensorCategory.RelativeSequence.SubquotientDominance
public import CatLib.TensorCategory.RelativeSequence.IndexRealization
public import CatLib.TensorCategory.RelativeSequence.CanonicalTranslations
public import CatLib.TensorCategory.RelativeSequence.TargetCriterion
public import CatLib.TensorCategory.RelativeSequence.TargetPairs
public import CatLib.TensorCategory.RelativeSequence.TargetExactness
public import CatLib.TensorCategory.Module.FreeRelativeProduct
public import CatLib.TensorCategory.RelativeSequence.FromKernel
public import CatLib.TensorCategory.RelativeSequence.GeneralBaseChange
public import CatLib.TensorCategory.RelativeSequence.InducedEmbedding
public import CatLib.TensorCategory.RelativeSequence.DualExistence
public import CatLib.TensorCategory.RelativeSequence.MarkedDuality
public import CatLib.TensorCategory.RelativeSequence.Representatives
public import CatLib.TensorCategory.Module.DualTriangle
public import CatLib.TensorCategory.Module.ExtensionSquare
public import CatLib.TensorCategory.RelativeSequence.MarkedOrbit
public import CatLib.TensorCategory.RelativeSequence.MarkedPresentation
public import CatLib.FusionCategory.Deligne.RegularCounterexample
public import CatLib.TensorCategory.RelativeSequence.NoActionComparison
public import CatLib.TensorCategory.RelativeSequence.TransposeLift
public import CatLib.TensorCategory.RelativeSequence.TransposeRestriction
public import CatLib.TensorCategory.RelativeSequence.CommonDual
public import CatLib.TensorCategory.RelativeSequence.MoritaUnion
public import CatLib.TensorCategory.RelativeSequence.ExchangeClasses
public import CatLib.TensorCategory.Module.RelativeFamilyActions
public import CatLib.TensorCategory.RelativeSequence.BalancedPair
public import CatLib.TensorCategory.RelativeSequence.ExchangeRepresentative
public import CatLib.TensorCategory.RelativeSequence.ExchangeRestriction
public import CatLib.TensorCategory.RelativeSequence.ExchangeComparison
public import CatLib.TensorCategory.RelativeSequence.ExtensionAlgebra
public import CatLib.TensorCategory.Module.InductionExactness
public import CatLib.TensorCategory.RelativeSequence.DeligneIndex
public import CatLib.TensorCategory.RelativeSequence.GroupScale
public import CatLib.TensorCategory.Module.Dimension.Bimodule
public import CatLib.CategoryTheory.Monoidal.Duality.Projectives

/-! # Exact sequences of tensor categories with respect to a module category

Pavel Etingof and Shlomo Gelaki,
[arXiv:1504.01300v1](https://arxiv.org/abs/1504.01300v1).
-/

open CatLib CatLib.RelativeSequence

-- Section 2. Generators and dimensions.
#check TransitiveAction
#check IsIndecomposableModuleCategory.transitive
#check TransitiveAction.indecomposable
#check ModuleWeight.proportional
#check ModuleWeight.internal
#check ModuleWeight.exact
#check ModuleWeight.normalization
#check ModuleWeight.commuting
#check slice
#check sliceHom
#check Extends
#check RelativeSequence.action
#check Surjective
#check surjective_iff
#check Extends.transitive
#check Extends.exactAction
#check BaseChange.transitive
#check Extends.factor
#check Extends.ratio
#check Extends.compare

-- Proposition 2.12. The embedding and restriction of module functors.
#check MixedRankOne.cover_epi
#check MixedRankOne.mono_comparison
#check MixedRankOne.mono_generator
#check MixedRankOne.dominant
#check EmbeddingModel.full
#check RestrictionModel.transitive
#check dual_separator
#check epi_lift_of_independent
#check TransitiveAction.coefficients
#check TransitiveAction.epi_sum
#check TransitiveAction.translate_quotient
#check RelativeSequence.surjective

-- Definition 3.1 and Theorem 3.4.
#check RelativeSequence.kernel
#check RelativeSequence.Normal
#check IsExact
#check Closed
#check closed_of_normal
#check Closed.quotient
#check Extends.normal_iff
#check Extends.dimension
#check Extends.dimension_criterion

-- Theorems 3.6(i)–(ii) and 3.8.
#check BalancedBifunctor.Evaluations.ofGenerators
#check pairing
#check evaluate_bijective
#check contract_bijective
#check RelativeSequence.induction
#check RelativeDeligneTensorProduct.comparison
#check BalancedBifunctor.evaluation
#check BalancedBifunctor.contraction_of_universal
#check closed_of_universal
#check zero_of_pure_tensors
#check transitive_of_separates
#check RelativeSequence.exact_iff
#check Closed.fusion

-- Theorem 4.1. Exactness in dual models and involutivity on the common module.
#check DualModel.dimension
#check DualModel.transitive
#check dual_exact
#check DualModuleCategory.doubleDualIsEquivalenceOfFaithful
#check recover
#check recover_monoidal
#check recover_lineator

-- Proposition 2.16. Algebraic integrality using the regular dual.
#check Extends.realized_ratio
#check Extends.integral_ratio
#check DualModel.regular
#check integral_of_dual

-- Theorem 3.6. Detection by the finite vector dual of induction.
#check vectorRestriction
#check vectorRestriction.extend
#check vectorRestriction.lift
#check vectorRestriction.detect
#check vectorRestriction.probe_finite
#check vectorRestriction.detects_zero
#check BalancedBifunctor.scalarEvaluation_apply
#check BalancedBifunctor.contraction_of_vector
#check vectorRestriction.of_universal
#check transitive_of_detection
#check VectorTest
#check closed_of_vector
#check exact_iff_vector

-- Scalar duality for a rigid finite abelian category.
#check FiniteVectorDual.probe_exact
#check FiniteVectorDual.represent_dual
#check FiniteVectorDual.represent
#check FiniteVectorDual.scalar_ext
#check FiniteVectorDual.scalar_bijective
#check FiniteVectorDual.scalarIso
#check FiniteVectorDual.scalar_exists
#check FiniteVectorDual.scalar_equivalence
#check FiniteVectorDual.scalar_family
#check FiniteVectorDual.scalar_reflects

-- Theorem 3.6. Pulling scalar kernels back between functor categories.
#check BifunctorSubstitution.substitute_full
#check DeligneTensorProduct.finiteRestriction_equivalence
#check FiniteVectorDual.of_kernel
#check FiniteVectorDual.kernel_equivalence
#check FiniteVectorDual.deligneEquivalence
#check FiniteVectorDual.deligneIso
#check BalancedBifunctor.liftedLineator_comm
#check BalancedBifunctor.liftedLineator_natural
#check BalancedBifunctor.liftedLineator_assoc
#check BalancedBifunctor.liftedLineator_unit
#check BalancedBifunctor.liftModuleIso
#check BalancedBifunctor.module_of_balanced
#check BalancedBifunctor.substituteModule_full
#check FiniteVectorDual.moduleEquivalence
#check RelativeSequence.pullback
#check pullbackIso
#check exact_iff_pullback

-- Theorem 3.6. Forward comparison by right extension of scalar kernels.
#check FiniteVectorDual.probeMap_bijective
#check FiniteVectorDual.probes_colimits
#check FiniteVectorDual.dualYoneda_equivalence
#check BalancedBifunctor.forget_reflectsColimitsOfShape
#check BalancedBifunctor.finite_hom
#check leftAdjoint_of_opposite
#check vectorRestriction.probe_colimits
#check vectorRestriction.leftAdjoint
#check vectorRestriction.pure_quotient
#check vectorRestriction.finite_equivalence
#check RelativeSequence.forward
#check forwardAdjunction
#check exact_iff_forward

-- Theorem 3.6. The forward comparison is naturally opposite induction.
#check FiniteVectorDual.probeAdjunction
#check FiniteVectorDual.probeAdjunction_natural
#check vectorRestriction.comparison
#check conjugateRightAdjoint
#check RelativeSequence.ordinaryModel
#check RelativeSequence.moduleModel
#check RelativeSequence.forwardIso
#check RelativeSequence.forwardInduction
#check RelativeSequence.exact_iff_induction

-- Theorem 4.1. Tensor models, evaluation and the dual action from the exterior equivalence.
#check FiniteTensorCategory.ofMonoidalEquivalence
#check FiniteTensorCategory.model
#check FiniteTensorCategory.resize
#check DualModel.locallySmall
#check DualModel.exists_evaluation
#check RightExactModuleFunctor.faithful_evaluation
#check DualModel.mixed
#check LinearAction.along
#check LinearAction.alongIso
#check LinearAction.linearAlong
#check ExteriorModel
#check restrictionAction
#check dual_action

-- Theorem 4.1. Identifying the mixed functor category by a rank-one generator.
#check DeligneTensorProduct.compare_via
#check DeligneTensorProduct.recognize
#check MixedRankOne.Represents
#check MixedRankOne.represents
#check MixedRankOne.represents_post
#check MixedRankOne.Represents.projective
#check MixedRankOne.Represents.separator
#check MixedRankOne.Represents.transport
#check MixedRankOne.Represents.equiv
#check MixedRankOne.choose_rank
#check MixedRankOne.ExteriorAction
#check MixedRankOne.check_rightExact
#check MixedRankOne.ExteriorAction.inclusion
#check MixedRankOne.ExteriorAction.exterior_map
#check MixedRankOne.ExteriorAction.pairing
#check MixedRankOne.ExteriorAction.endEquiv_tmul
#check MixedRankOne.ExteriorAction.comparison
#check ExteriorModel.of_action
#check dual_of_exterior

-- Theorem 4.1. Coherent right translations on the dual product.
#check MixedRankOne.pre
#check MixedRankOne.translations
#check MixedRankOne.translations_monoidal
#check RestrictAction.restriction_monoidal
#check LinearAction.alongLinear
#check Translations.along
#check Translations.translate
#check dualTranslations

-- Regular base change. Construct the embedding and recognize the orbit by its internal end.
#check orbit_full_of_dimension
#check Extends.regular_orbit
#check dualTranslations_slice
#check DualModel.base
#check DualModel.base_linear
#check DualModel.baseIso
#check translates_exact
#check liftTranslations
#check tensor_of_evaluation
#check translation_embedding
#check ExteriorTranslations
#check ExteriorTranslations.extends_action
#check DualModel.regular_equivalence
#check regular_dual_orbit

-- Evaluation, change of presentation and the tensor criterion.
#check tensor_of_exact_evaluation
#check DualModel.evalAction
#check DualModel.evalLinear
#check DualModel.evalTransitive
#check DualModel.tensor_of_intertwiner
#check DualModel.move_transitive
#check DualModel.move
#check DualModel.moveIso

-- Surjectivity under naturality in the module variable alone.
#check surjective_of_translates
#check surjective_of_slice

-- Definition 3.1(ii) and Lemma 3.3(ii)–(iii).
#check CatLib.RelativeSequence.unit_factor
#check CatLib.RelativeSequence.unit_epi
#check CatLib.RelativeSequence.slice_right_adjoint
#check CatLib.RelativeSequence.largest_of_components
#check CatLib.RelativeSequence.exists_largest
#check CatLib.RelativeSequence.onSlice_iff
#check CatLib.RelativeSequence.largest_iff_components
#check CatLib.RelativeSequence.normal_iff_largest
#check CatLib.RelativeSequence.image_of_projective_factors
#check CatLib.RelativeSequence.closed_of_projectives
#check CatLib.RelativeSequence.Extends.normal_iff_projectives

-- Definition 3.1(i), Remark 3.2 and Lemma 3.3(i),(iii).
#check CatLib.RelativeSequence.largest_subobject_of_components
#check CatLib.RelativeSequence.LargestSliceSubobject.projective_factor
#check CatLib.RelativeSequence.NormalAt.of_iso
#check CatLib.RelativeSequence.SubnormalAt.of_iso
#check CatLib.RelativeSequence.NormalAt.dual
#check CatLib.RelativeSequence.SubnormalAt.dual
#check CatLib.RelativeSequence.Extends.subobjects_of_normal
#check CatLib.RelativeSequence.Extends.normal_iff_injectives
#check CatLib.RelativeSequence.Extends.normal_iff_subobjects

-- Subquotient dominance and Theorem 3.4.
#check CatLib.ProjectiveEvaluation.column_extend
#check CatLib.ProjectiveEvaluation.probe_ext
#check CatLib.ProjectiveEvaluation.mono_app
#check CatLib.ProjectiveEvaluation.projective
#check CatLib.ProjectiveEvaluation.dominant
#check CatLib.RelativeSequence.Extends.transitive_of_subquotients
#check CatLib.RelativeSequence.Extends.surjective_iff_dominant
#check CatLib.RelativeSequence.Extends.dominant_dimension_criterion
#check CatLib.RelativeSequence.Extends.exact_iff_dominant_dimension

-- Proposition 2.16 from exterior translations and the resulting index gap.
#check CatLib.RelativeSequence.internalEnd_unit_mono
#check CatLib.RelativeSequence.Extends.realized_ratio_mono
#check CatLib.RelativeSequence.regular_dual_extension
#check CatLib.RelativeSequence.ExteriorTranslations.realize_index
#check CatLib.RelativeSequence.ExteriorTranslations.integral_index
#check CatLib.RelativeSequence.ExteriorTranslations.index_gap
#check CatLib.RelativeSequence.ExteriorTranslations.exact_iff_index_lt_two

-- Regular translations on a Deligne product and the endofunctor model.
#check CatLib.ModuleFunctor.Pointwise.line
#check CatLib.ModuleFunctor.Pointwise.line_fac
#check CatLib.ModuleFunctor.Pointwise.structureOnPoint
#check CatLib.ModuleFunctor.Pointwise.lifted
#check CatLib.ModuleFunctor.Pointwise.isColimit
#check CatLib.ModuleFunctor.Pointwise.hasColimits
#check CatLib.ModuleFunctor.Pointwise.forget_preserves
#check CatLib.RightExactModuleFunctor.createsShape
#check CatLib.RightExactModuleFunctor.evaluation_rightExact
#check CatLib.RestrictAction.orbit_rightExact
#check CatLib.RestrictAction.linear_of_endofunctors
#check CatLib.MixedRankOne.ExteriorAction.transported
#check CatLib.MixedRankOne.ExteriorAction.familyIso
#check CatLib.MixedRankOne.ExteriorAction.ofIso
#check CatLib.RelativeSequence.exterior_of_slice
#check CatLib.RelativeSequence.regularSlice
#check CatLib.RelativeSequence.endTranslations
#check CatLib.RelativeSequence.endTranslations_monoidal
#check CatLib.RelativeSequence.exterior_of_endofunctors
#check CatLib.RelativeSequence.ExteriorRight.act
#check CatLib.RelativeSequence.ExteriorRight.rex
#check CatLib.RelativeSequence.ExteriorRight.comp
#check CatLib.RelativeSequence.ExteriorRight.comp_map
#check CatLib.RelativeSequence.ExteriorRight.comp_param
#check CatLib.RelativeSequence.ExteriorRight.unit
#check CatLib.RelativeSequence.ExteriorRight.mul
#check CatLib.RelativeSequence.ExteriorRight.unit_app
#check CatLib.RelativeSequence.ExteriorRight.mul_app
#check CatLib.RelativeSequence.ExteriorRight.natural_left
#check CatLib.RelativeSequence.ExteriorRight.natural_right
#check CatLib.RelativeSequence.ExteriorRight.pentagon
#check CatLib.RelativeSequence.ExteriorRight.left_unit
#check CatLib.RelativeSequence.ExteriorRight.right_unit
#check CatLib.RelativeSequence.ExteriorRight.act_monoidal
#check CatLib.RelativeSequence.ExteriorRight.rightAction
#check CatLib.RelativeSequence.ExteriorRight.linear
#check CatLib.RelativeSequence.ExteriorRight.additive
#check CatLib.RelativeSequence.ExteriorRight.sliceComp
#check CatLib.RelativeSequence.ExteriorRight.sliceIso
#check CatLib.RelativeSequence.ExteriorRight.canonical

-- Free module categories, restriction to the slice and the original dominance test.
#check CatLib.DeligneTensorProduct.change
#check CatLib.DeligneTensorProduct.extendIsoTo
#check CatLib.DeligneTensorProduct.extendIsoTo_app
#check CatLib.FreeModulePresentation.pair
#check CatLib.FreeModulePresentation.IsFree
#check CatLib.FreeModulePresentation.IsFree.product
#check CatLib.FreeModulePresentation.IsFree.slice
#check CatLib.FreeModulePresentation.pair_rex
#check CatLib.FreeModulePresentation.pair_map
#check CatLib.FreeModulePresentation.onPairs
#check CatLib.FreeModulePresentation.IsFree.hasLineator
#check CatLib.FreeModulePresentation.IsFree.restrict
#check CatLib.FreeModulePresentation.atUnit
#check CatLib.FreeModulePresentation.IsFree.essSurj
#check CatLib.FreeModulePresentation.line_map
#check CatLib.FreeModulePresentation.spread
#check CatLib.FreeModulePresentation.atSlice
#check CatLib.FreeModulePresentation.atPair
#check CatLib.FreeModulePresentation.IsFree.equivariant
#check CatLib.FreeModulePresentation.IsFree.full
#check CatLib.FreeModulePresentation.IsFree.faithful
#check CatLib.FreeModulePresentation.IsFree.equivalence
#check CatLib.RelativeSequence.ExteriorRight.regular_rex
#check CatLib.RelativeSequence.ExteriorRight.orbit_rex
#check CatLib.RelativeSequence.ExteriorRight.free
#check CatLib.RelativeSequence.ExteriorRight.restriction
#check CatLib.RelativeSequence.ExteriorRight.restriction_equivalence
#check CatLib.RelativeSequence.ExteriorRight.dominant_iff
#check CatLib.RelativeSequence.ExteriorRight.restriction_linear
#check CatLib.RelativeSequence.ExteriorRight.exactness

-- The target C ⊠ End(M), composition of exterior pairs and finiteness of Rex.
#check CatLib.abelianOfConservativeRightAdjoint
#check CatLib.ProjectiveEvaluation.ev
#check CatLib.ProjectiveEvaluation.ev_colimits
#check CatLib.ProjectiveEvaluation.yoneda
#check CatLib.ProjectiveEvaluation.yoneda_natural
#check CatLib.ProjectiveEvaluation.free
#check CatLib.ProjectiveEvaluation.adj
#check CatLib.ProjectiveEvaluation.generates
#check CatLib.ProjectiveEvaluation.faithful
#check CatLib.ProjectiveEvaluation.reflects
#check CatLib.ProjectiveEvaluation.ev_additive
#check CatLib.ProjectiveEvaluation.ev_linear
#check CatLib.ProjectiveEvaluation.probe_separator
#check CatLib.ProjectiveEvaluation.locallySmall
#check CatLib.ProjectiveEvaluation.abelian
#check CatLib.ProjectiveEvaluation.finiteAbelian
#check CatLib.ProjectiveEvaluation.postIso
#check CatLib.ProjectiveEvaluation.postIso_column
#check CatLib.ProjectiveEvaluation.vector
#check CatLib.ProjectiveEvaluation.probeEquiv
#check CatLib.ProjectiveEvaluation.vector_post
#check CatLib.RexExterior.exterior
#check CatLib.RexExterior.pointwise
#check CatLib.RexExterior.pairing
#check CatLib.RexExterior.inclusion
#check CatLib.RexExterior.onProbe
#check CatLib.RexExterior.vector_pair
#check CatLib.RexExterior.endEquiv
#check CatLib.RexExterior.endEquiv_tmul
#check CatLib.RexExterior.comparison
#check CatLib.RexExterior.model
#check CatLib.RelativeSequence.ExteriorRight.deligneTarget
#check CatLib.RelativeSequence.ExteriorRight.exists_target
#check CatLib.RelativeSequence.ExteriorRight.includeAt
#check CatLib.RelativeSequence.ExteriorRight.evaluatePair
#check CatLib.RelativeSequence.ExteriorRight.target_pairs

-- Section 2.8 and the unit-slice description of the kernel.
#check CatLib.RelativeSequence.ExteriorRight.functor_exact
#check CatLib.RelativeSequence.ExteriorRight.exact_of_monoidal
#check CatLib.RelativeSequence.ExteriorRight.slice_iff

-- Free relative Deligne products, their balanced transformations and endofunctors.
#check CatLib.RelativeDeligneTensorProduct.pairProduct_monoidal
#check CatLib.RelativeDeligneTensorProduct.firstEnd
#check CatLib.RelativeDeligneTensorProduct.secondEnd
#check CatLib.RelativeDeligneTensorProduct.firstIso
#check CatLib.RelativeDeligneTensorProduct.secondIso
#check CatLib.FreeBalanced.pure
#check CatLib.FreeBalanced.Free
#check CatLib.FreeBalanced.Free.prod
#check CatLib.FreeBalanced.acting
#check CatLib.FreeBalanced.onPairs
#check CatLib.FreeBalanced.onPairs_rex
#check CatLib.FreeBalanced.family
#check CatLib.FreeBalanced.rex
#check CatLib.FreeBalanced.rex_flip
#check CatLib.FreeBalanced.cmp
#check CatLib.FreeBalanced.cmp_map
#check CatLib.FreeBalanced.cmp_param
#check CatLib.FreeBalanced.pureBal
#check CatLib.FreeBalanced.bal
#check CatLib.FreeBalanced.bal_app
#check CatLib.FreeBalanced.bal_nat
#check CatLib.FreeBalanced.bal_param
#check CatLib.FreeBalanced.bal_second
#check CatLib.FreeBalanced.bal_unit
#check CatLib.FreeBalanced.bal_assoc
#check CatLib.FreeBalanced.pair
#check CatLib.FreeBalanced.pair_map
#check CatLib.FreeBalanced.balanced
#check CatLib.FreeBalanced.tensor
#check CatLib.FreeBalanced.slice_nat
#check CatLib.FreeBalanced.pureMap
#check CatLib.FreeBalanced.extend
#check CatLib.FreeBalanced.extend_app
#check CatLib.FreeBalanced.extend_second
#check CatLib.FreeBalanced.extend_first
#check CatLib.FreeBalanced.extendNat
#check CatLib.FreeBalanced.extend_unit
#check CatLib.FreeBalanced.balanceMap
#check CatLib.FreeBalanced.extend_comm
#check CatLib.FreeBalanced.extendBalanced
#check CatLib.FreeBalanced.determined
#check CatLib.FreeBalanced.rex_slice
#check CatLib.FreeBalanced.restrict
#check CatLib.FreeBalanced.restrict_faithful
#check CatLib.FreeBalanced.restrict_full
#check CatLib.FreeBalanced.universal
#check CatLib.FreeBalanced.atUnit
#check CatLib.FreeBalanced.atUnit_app
#check CatLib.FreeBalanced.unitIso
#check CatLib.FreeBalanced.relative

-- Recovery of the action and coherent translations from Definition 3.1(ii).
#check CatLib.StableImage.Stable
#check CatLib.StableImage.closed
#check CatLib.StableImage.action
#check CatLib.StableImage.inclusion
#check CatLib.StableImage.linear
#check CatLib.RelativeSequence.slice_full
#check CatLib.RelativeSequence.slice_faithful
#check CatLib.RelativeSequence.stable
#check CatLib.RelativeSequence.kernelAction
#check CatLib.RelativeSequence.kernelSlice
#check CatLib.RelativeSequence.kernelLinear
#check CatLib.RelativeSequence.of_kernel

-- Base change to an arbitrary exact indecomposable left module.
#check CatLib.RelativeDeligneTensorProduct.firstFunctor
#check CatLib.RelativeDeligneTensorProduct.firstAction
#check CatLib.RelativeDeligneTensorProduct.firstPoint
#check CatLib.RelativeDeligneTensorProduct.firstPoint_left
#check CatLib.RelativeDeligneTensorProduct.firstPoint_right
#check CatLib.RelativeDeligneTensorProduct.first_rex
#check CatLib.RelativeDeligneTensorProduct.orbitIso
#check CatLib.RelativeDeligneTensorProduct.firstPoint_unit
#check CatLib.RelativeDeligneTensorProduct.firstTensor_app
#check CatLib.RelativeDeligneTensorProduct.firstPoint_mul
#check CatLib.RelativeDeligneTensorProduct.firstLinear
#check CatLib.RelativeDeligneTensorProduct.firstFamily
#check CatLib.RelativeSequence.ExteriorRight.regularRight
#check CatLib.RelativeSequence.ExteriorRight.regularFree
#check CatLib.RelativeSequence.ExteriorRight.regularRex
#check CatLib.RelativeSequence.ExteriorRight.base
#check CatLib.RelativeSequence.ExteriorRight.basePair
#check CatLib.RelativeSequence.ExteriorRight.baseChange
#check CatLib.RelativeSequence.ExteriorRight.unitBase
#check CatLib.RelativeSequence.ExteriorRight.base_rex
#check CatLib.RelativeSequence.ExteriorRight.base_linear
#check CatLib.RelativeSequence.ExteriorRight.ofFamily
#check CatLib.RelativeSequence.ExteriorRight.baseExterior
#check CatLib.RelativeSequence.general_base_change

-- Construction and fullness of the induced tensor embedding.
#check CatLib.RelativeDeligneTensorProduct.firstSecond
#check CatLib.RelativeDeligneTensorProduct.secondFirst
#check CatLib.RelativeDeligneTensorProduct.firstSecond_app
#check CatLib.RelativeDeligneTensorProduct.secondFirst_app
#check CatLib.RelativeDeligneTensorProduct.interchange
#check CatLib.RelativeDeligneTensorProduct.interchange_app
#check CatLib.RelativeDeligneTensorProduct.second_naturality
#check CatLib.RelativeDeligneTensorProduct.second_first
#check CatLib.RelativeDeligneTensorProduct.second_map
#check CatLib.RelativeDeligneTensorProduct.second_rex
#check CatLib.RelativeDeligneTensorProduct.cross_nat
#check CatLib.RelativeDeligneTensorProduct.cross_left
#check CatLib.RelativeDeligneTensorProduct.cross_unit
#check CatLib.RelativeDeligneTensorProduct.cross_mul
#check CatLib.RelativeDeligneTensorProduct.secondLinear
#check CatLib.RelativeDeligneTensorProduct.cross_right
#check CatLib.RelativeDeligneTensorProduct.secondLift
#check CatLib.RelativeDeligneTensorProduct.secondTensor_app
#check CatLib.RelativeDeligneTensorProduct.secondUnit_app
#check CatLib.RelativeDeligneTensorProduct.cross_one
#check CatLib.RelativeDeligneTensorProduct.cross_pair
#check CatLib.RelativeDeligneTensorProduct.secondMonoidal
#check CatLib.RelativeDeligneTensorProduct.component
#check CatLib.RelativeDeligneTensorProduct.component_app
#check CatLib.RelativeDeligneTensorProduct.component_nat
#check CatLib.RelativeDeligneTensorProduct.component_first
#check CatLib.RelativeDeligneTensorProduct.component_action
#check CatLib.RelativeDeligneTensorProduct.component_generated
#check CatLib.RelativeDeligneTensorProduct.second_balance
#check CatLib.RelativeDeligneTensorProduct.component_balance
#check CatLib.RelativeDeligneTensorProduct.recover
#check CatLib.RelativeDeligneTensorProduct.recover_app
#check CatLib.RelativeDeligneTensorProduct.recover_comm
#check CatLib.RelativeDeligneTensorProduct.secondLift_full
#check CatLib.RelativeSequence.ExteriorRight.secondSlice
#check CatLib.RelativeSequence.ExteriorRight.secondSlice_ff
#check CatLib.RelativeSequence.ExteriorRight.second_full
#check CatLib.RelativeSequence.ExteriorRight.dual_embedding

-- General duality from Definition 3.1(ii), including the dual slice lineator.
#check CatLib.RelativeDeligneTensorProduct.sliceFamily
#check CatLib.RelativeDeligneTensorProduct.sliceMap
#check CatLib.RelativeDeligneTensorProduct.mixedSlice
#check CatLib.RelativeDeligneTensorProduct.mixedLinear
#check CategoryTheory.NatTrans.IsMonoidal.app_unit_comp_η
#check CategoryTheory.NatTrans.IsMonoidal.app_tensor_comp_δ
#check CatLib.RestrictAction.nested_assoc
#check CatLib.RestrictAction.nested_unit
#check CatLib.RestrictAction.tensor_act
#check CatLib.RestrictAction.square_assoc
#check CatLib.RestrictAction.square
#check CatLib.RelativeSequence.ExteriorRight.ofFamilyIso
#check CatLib.RelativeSequence.ExteriorRight.mixed_lineator
#check CatLib.RelativeSequence.transportSlice
#check CatLib.RelativeSequence.dual_slice
#check CatLib.RelativeSequence.general_duality
#check CatLib.RelativeSequence.exists_general_duality
#check CatLib.RelativeSequence.dualTranslations_model
#check CatLib.RelativeSequence.dual_exact_of_full

-- Reconstruction of the dual tensor quotient, with the module actions fixed.
#check CatLib.RelativeSequence.translationFamily
#check CatLib.RelativeSequence.JointTranslations
#check CatLib.RelativeSequence.JointTranslations.weak
#check CatLib.RelativeSequence.JointTranslations.along
#check CatLib.RelativeSequence.translationFamilyIso
#check CatLib.RelativeSequence.ExteriorRight.translationComparison
#check CatLib.RelativeSequence.ExteriorRight.fromTranslations
#check CatLib.RelativeSequence.ExteriorRight.fromTranslations_monoidal
#check CatLib.RelativeSequence.ExteriorRight.fromTranslations_linear
#check CatLib.RestrictAction.reconstruct
#check CatLib.RestrictAction.monoidal_equal
#check CatLib.RelativeSequence.ExteriorRight.translation_evaluation
#check CatLib.RelativeSequence.ExteriorRight.fromTranslations_exact
#check CatLib.RelativeSequence.ExteriorRight.HasQuotient
#check CatLib.RelativeSequence.ExteriorRight.hasQuotient
#check CatLib.RelativeSequence.dual_of_quotient
#check CatLib.RelativeSequence.dualTranslations_joint
#check CatLib.RelativeSequence.dual_slice_joint
#check CatLib.RelativeSequence.marked_duality
#check CatLib.RelativeSequence.ExteriorRight.rightComparisonOfAction

-- Extension classes and the comparison of dual restrictions.
#check CatLib.RelativeSequence.Extension.mk
#check CatLib.RelativeSequence.Extension.constraint
#check CatLib.RelativeSequence.Extension.Equivalent
#check CatLib.RelativeSequence.ExtensionClasses
#check CatLib.RelativeSequence.representative
#check CatLib.RelativeSequence.Extension.hasQuotient
#check CatLib.IdentityLineator.Comparison.symm
#check CatLib.IdentityLineator.Comparison.symm_iso
#check CatLib.IdentityLineator.cancel
#check CatLib.IdentityLineator.comparisonEquivalence
#check CatLib.IdentityLineator.mapExact_equivalence
#check CatLib.IdentityLineator.ofMonoidalLax
#check CatLib.IdentityLineator.ofMonoidal
#check CatLib.RestrictAction.triangle
#check CatLib.RestrictAction.triangleDual
#check CatLib.RestrictAction.triangleDual_monoidal
#check CatLib.RestrictAction.triangleDual_equivalence
#check CatLib.RestrictAction.triangleDual_lineator
#check CatLib.RestrictAction.triangleDualIso
#check CatLib.RestrictAction.triangleDualIso_monoidal
#check CatLib.RelativeSequence.dual_on

-- Extension and comparison of endofunctors across the marked slice.
#check CatLib.RelativeSequence.markedSlice
#check CatLib.RelativeSequence.marked_orbit
#check CatLib.ExtensionLift.orbit
#check CatLib.ExtensionLift.lift
#check CatLib.ExtensionLift.comparison
#check CatLib.ExtensionLift.atSlice
#check CatLib.ExtensionLift.hom_ext
#check CatLib.ExtensionLift.unit
#check CatLib.ExtensionLift.mul
#check CatLib.ExtensionLift.unit_app
#check CatLib.ExtensionLift.mul_app
#check CatLib.ExtensionLift.natural
#check CatLib.ExtensionLift.natural_obj
#check CatLib.ExtensionLift.monoidal
#check CatLib.ExtensionLift.underlying
#check CatLib.ExtensionLift.unique
#check CatLib.ExtensionLift.lineator_square
#check CatLib.ExtensionLift.transport_square
#check CatLib.ExtensionLift.marked
#check CatLib.ExtensionLift.square

-- Induced modules and equivariant restriction.
#check CatLib.InducedModule.paired
#check CatLib.InducedModule.constraint
#check CatLib.InducedModule.balance
#check CatLib.InducedModule.shifted
#check CatLib.InducedModule.shifted_balance
#check CatLib.InducedModule.underlyingIso
#check CatLib.InducedModule.shifted_naturality
#check CatLib.InducedModule.pairIso
#check CatLib.InducedModule.ext
#check CatLib.InducedModule.linear
#check CatLib.InducedModule.atUnit
#check CatLib.InducedModule.atUnit_app
#check CatLib.InducedModule.left_unit
#check CatLib.InducedModule.atUnit_balanced
#check CatLib.InducedModule.atUnit_action
#check CatLib.InducedModule.atUnit_linear
#check CatLib.InducedModule.restriction
#check CatLib.InducedModule.pairingIso
#check CatLib.InducedModule.spreadBalanced
#check CatLib.InducedModule.spread_app
#check CatLib.InducedModule.equivariant
#check CatLib.InducedModule.full
#check CatLib.InducedModule.faithful
#check CatLib.InducedModule.essSurj
#check CatLib.InducedModule.equivalence
#check CatLib.RelativeSequence.marked_restriction

-- Definition 3.1(ii) and marked extensions.
#check CatLib.RelativeSequence.Extension.ofSequence
#check CatLib.RelativeSequence.Extension.conditions

-- Theorem 3.6 and the obstruction to the printed final actions.
#check CatLib.RelativeSequence.ActionObstruction.two_nonunits
#check CatLib.RelativeSequence.ActionObstruction.not_full
#check CatLib.Semisimple.faithful_on_simples
#check CatLib.DeligneTensorProduct.faithful_on_pairs
#check CatLib.RelativeSequence.ActionObstruction.post_full
#check CatLib.RelativeSequence.ActionObstruction.post_not_equivalence
#check CatLib.RelativeSequence.ActionObstruction.regular_not_equivalence
#check CatLib.RelativeSequence.ActionObstruction.action_nonzero
#check CatLib.RelativeSequence.ActionObstruction.action_faithful
#check CatLib.RelativeSequence.ActionObstruction.exterior_action_faithful
#check CatLib.RelativeSequence.ActionObstruction.kernelFunctor
#check CatLib.RelativeSequence.ActionObstruction.Obstructed
#check CatLib.RelativeSequence.ActionObstruction.obstructed
#check CatLib.RelativeDeligneTensorProduct.atUnit_equivalence
#check CatLib.RelativeDeligneTensorProduct.atUnit_square
#check CatLib.RelativeSequence.ActionObstruction.tensor_not_equivalence
#check CatLib.RelativeSequence.ActionObstruction.rex_not_equivalence
#check CatLib.RelativeSequence.ActionObstruction.Distinguishes
#check CatLib.RelativeSequence.ActionObstruction.regular_separates
#check CatLib.RelativeSequence.ActionObstruction.whole_kernel
#check CatLib.RelativeSequence.ActionObstruction.parity

-- The two natural isomorphisms fail for the regular example.
#check CatLib.RelativeSequence.ActionObstruction.Distinguishes.no_action_iso
#check CatLib.RelativeSequence.ActionObstruction.Distinguishes.no_action_induction

-- Proposition 4.2. Transposition of marked kernel embeddings.
#check CatLib.ExtensionLift.unique_over
#check CatLib.RelativeSequence.DualModel.transpose
#check CatLib.RelativeSequence.DualModel.restricted_action
#check CatLib.RelativeSequence.DualModel.transpose_action
#check CatLib.ExtensionLift.Interchange
#check CatLib.ExtensionLift.interchange_flip
#check CatLib.ExtensionLift.interchange_of_lift
#check CatLib.ExtensionLift.transpose_lift

-- Proposition 4.2. Monoidal recovery of the quotient on the common module.
#check CatLib.IdentityLineator.right_of_square
#check CatLib.IdentityLineator.transpose_pull_map
#check CatLib.IdentityLineator.transpose_pull

-- Proposition 4.2(ii) via classification by factorizations with fixed dual endpoints.
#check CatLib.RelativeSequence.ExteriorRight.pair_of_right
#check CatLib.FiniteFactorization.firstFactor_equivalence
#check CatLib.FiniteFactorization.partner
#check CatLib.FiniteFactorization.partner_cancel
#check CatLib.FiniteFactorization.partner_square
#check CatLib.FiniteFactorization.Induced.RepresentsAt
#check CatLib.FiniteFactorization.betaAt
#check CatLib.FiniteFactorization.Induced.RepresentsAt.beta_eq
#check CatLib.RelativeSequence.Extension.IsForward.recover
#check CatLib.RelativeSequence.Extension.reverseClasses
#check CatLib.RelativeSequence.Extension.reverse_alpha
#check CatLib.RelativeSequence.DualModel.transposeAlong
#check CatLib.RelativeSequence.DualModel.transposeAlong_map
#check CatLib.ExtensionLift.transpose_lift_along
#check CatLib.IdentityLineator.quotient_lineator
#check CatLib.IdentityLineator.recover_translation_map
#check CatLib.IdentityLineator.recover_translations
#check CatLib.FiniteFactorization.Diagram.IsReverse.recover
#check CatLib.FiniteFactorization.alpha_beta
#check CatLib.FiniteFactorization.betaAt_injective
#check CatLib.RelativeSequence.DualModel.oppositeEndpoint
#check CatLib.RelativeSequence.Extension.factorizationEquiv
#check CatLib.RelativeSequence.Extension.commonDual
#check CatLib.RelativeSequence.Extension.regularKernel

-- Proposition 4.2(i), corresponding modules and the full disjoint union.
#check CatLib.RestrictAction.round
#check CatLib.RelativeSequence.DualModel.Sends
#check CatLib.RelativeSequence.DualModel.witness
#check CatLib.RelativeSequence.DualModel.ofWitness
#check CatLib.RelativeSequence.DualModel.common_witness
#check CatLib.RelativeSequence.Extension.morita_classes
#check CatLib.RelativeSequence.Extension.commonDual_apply
#check CatLib.RelativeSequence.Extension.commonDual_refl
#check CatLib.RelativeSequence.Extension.commonDual_trans
#check CatLib.RelativeSequence.KernelModule
#check CatLib.RelativeSequence.KernelModule.setoid
#check CatLib.RelativeSequence.KernelModule.Index
#check CatLib.RelativeSequence.KernelModule.classOf
#check CatLib.RelativeSequence.KernelModule.class_eq
#check CatLib.RelativeSequence.KernelModule.exact
#check CatLib.RelativeSequence.KernelModule.Product
#check CatLib.RelativeSequence.KernelModule.product
#check CatLib.RelativeSequence.KernelModule.Total
#check CatLib.RelativeSequence.KernelModule.sends_of_class
#check CatLib.RelativeSequence.KernelModule.class_iff
#check CatLib.RelativeSequence.KernelModule.image_exists
#check CatLib.RelativeSequence.KernelModule.preimage_exists
#check CatLib.RelativeSequence.KernelModule.indexMap
#check CatLib.RelativeSequence.KernelModule.index_sends
#check CatLib.RelativeSequence.KernelModule.index_bijective
#check CatLib.RelativeSequence.KernelModule.indexEquiv
#check CatLib.RelativeSequence.KernelModule.totalEquiv
#check CatLib.RelativeSequence.KernelModule.totalEquiv_index

-- Section 4.2, exchanging endpoints in factorization coordinates.
#check CatLib.FiniteFactorization.Diagram.swappedFirst
#check CatLib.FiniteFactorization.Diagram.swapped_exact
#check CatLib.FiniteFactorization.Diagram.swapTensor
#check CatLib.FiniteFactorization.Diagram.Equivalent.swapTensor
#check CatLib.FiniteFactorization.Diagram.swapTensor_twice
#check CatLib.FiniteFactorization.swapTensorEquiv
#check CatLib.RelativeSequence.Extension.exchange
#check CatLib.RelativeSequence.Extension.exchange_factorization
#check CatLib.RelativeSequence.Extension.exchange_symm
#check CatLib.RelativeSequence.Extension.exchange_twice
#check CatLib.RelativeSequence.Extension.exchange_trans
#check CatLib.RelativeSequence.Extension.exchangeAt

-- The family of module functors defined by the balanced product in (8).
#check CatLib.RelativeDeligneTensorProduct.balancedFamily
#check CatLib.RelativeDeligneTensorProduct.first_balance
#check CatLib.RelativeDeligneTensorProduct.translations
#check CatLib.RelativeDeligneTensorProduct.familyBalance
#check CatLib.RelativeDeligneTensorProduct.balancedLinear
#check CatLib.RelativeDeligneTensorProduct.familySecond
#check CatLib.RelativeDeligneTensorProduct.familyModule
#check CatLib.RelativeDeligneTensorProduct.familyInterchange
#check CatLib.RelativeDeligneTensorProduct.familyPostLinear
#check CatLib.RelativeDeligneTensorProduct.family_rightExact

-- The two-variable comparison on the entire relative product.
#check CatLib.ExtensionLift.restrictPair
#check CatLib.ExtensionLift.restrictPair_app
#check CatLib.ExtensionLift.restrictPair_natural
#check CatLib.ExtensionLift.pair
#check CatLib.ExtensionLift.pairIso
#check CatLib.ExtensionLift.pairCongr
#check CatLib.RelativeSequence.mixedPair
#check CatLib.RelativeSequence.Extension.balanced_pair

-- Section 4.2, realization of the exchange on the balanced module.
#check CatLib.FiniteFactorization.firstFactor_identity
#check CatLib.FiniteFactorization.regular_square
#check CatLib.FiniteFactorization.Diagram.exchangeTranslations
#check CatLib.FiniteFactorization.Diagram.exchangePair
#check CatLib.FiniteFactorization.Induced.sliceAlong
#check CatLib.FiniteFactorization.Induced.along
#check CatLib.FiniteFactorization.Induced.exists_reverse
#check CatLib.separator_of_simple_quotients
#check CatLib.translate_separator
#check CatLib.transitive_of_reachable
#check CatLib.TransitiveAction.transport
#check CatLib.RelativeSequence.DualModel.precomposition_transitive
#check CatLib.RelativeSequence.Extension.IsForward.exchange_model
#check CatLib.RelativeSequence.Extension.IsForward.exchange_induced
#check CatLib.RelativeSequence.Extension.IsForward.exchange_eq
#check CatLib.RelativeSequence.Extension.IsForward.exchange_representative

-- Section 4.2, comparison with dual restriction in (8).
#check CatLib.RelativeSequence.DualModel.postcomposition_dual
#check CatLib.RelativeSequence.Extension.exchange_restriction

-- Section 4.2, monoidal identification of the inclusion in the same model.
#check CatLib.SliceAction.changeSlice
#check CatLib.SliceAction.transportIso
#check CatLib.SliceAction.transportIso_app
#check CatLib.SliceAction.transport
#check CatLib.SliceAction.identifies_lift
#check CatLib.SliceAction.restrict
#check CatLib.SliceAction.lift_along
#check CatLib.RelativeDeligneTensorProduct.familySliceAction
#check CatLib.RelativeSequence.DualModel.marked_postcomposition

-- The algebra of the unit slice presents the induced module.
#check CatLib.RelativeSequence.evaluate_one
#check CatLib.RelativeSequence.evaluate_mul
#check CatLib.RelativeSequence.slice_end
#check CatLib.RelativeSequence.slice_modules
#check CatLib.RelativeSequence.Extension.modules

-- Proposition 2.14 and Question 2.15 for arbitrary tensor inclusions.
#check CatLib.RightModules.exists_semisimple_regular
#check CatLib.RightModules.semisimple_map_regular
#check CatLib.RightModules.exact_of_semisimple_regular
#check CatLib.InducedModule.reverseModule
#check CatLib.InducedModule.imageEquivalence
#check CatLib.InducedModule.ofFlip
#check CatLib.InducedModule.imageSlice
#check CatLib.InducedModule.reverseProduct
#check CatLib.InducedModule.pairComparison
#check CatLib.InducedModule.imageProduct
#check CatLib.InducedModule.inducedSlice
#check CatLib.InducedModule.universal
#check CatLib.InducedModule.exists_exact
#check CatLib.InducedModule.exact

-- Proposition 2.16 directly on the Deligne product in (5).
#check CatLib.RelativeSequence.ExteriorRight.subAction
#check CatLib.RelativeSequence.ExteriorRight.subLinear
#check CatLib.RelativeSequence.ExteriorRight.into_slice
#check CatLib.RelativeSequence.ExteriorRight.deligne_index

-- Theorems 2.9 and 2.11, corrected Proposition 2.10 and its index-two counterexample.
#check CatLib.ProjectiveEvaluation.columns
#check CatLib.ProjectiveEvaluation.coproduct
#check CatLib.ProjectiveEvaluation.projective_of_exact
#check CatLib.RelativeSequence.Extends.projective_image
#check CatLib.RelativeSequence.ExteriorRight.deligne_projective
#check CatLib.ModuleWeight.Normalized
#check CatLib.ModuleWeight.exists_normalized
#check CatLib.ModuleWeight.Normalized.internal_dim
#check CatLib.ModuleWeight.Normalized.unique
#check CatLib.RelativeSequence.Extends.slice_dimension_sq
#check CatLib.RelativeSequence.Extends.regular_coefficient
#check CatLib.RelativeSequence.Extends.printed_coefficient_iff
#check CatLib.RelativeSequence.regular_entry
#check CatLib.RelativeSequence.Extends.regular_image
#check CatLib.RelativeSequence.Extends.regular_image_eq
#check CatLib.RelativeSequence.Extends.unit_summand
#check CatLib.RelativeSequence.ScaleFailure
#check CatLib.RelativeSequence.ScaleFailure.of_ordinary
#check CatLib.RelativeSequence.ScaleFailure.of_hopf
#check CatLib.RelativeSequence.ScaleFailure.two

-- Section 2.7, equation (4) and the nonzero proviso for Proposition 2.7.
#check CatLib.ModuleWeight.Positive.dual_dimension
#check CatLib.Bimodule.carrier_positive
#check CatLib.Bimodule.regular_represents
#check CatLib.Bimodule.carrier_scale
#check CatLib.Bimodule.asDual
#check CatLib.Bimodule.carrier_dimension
#check CatLib.Bimodule.integral_ratio
#check CatLib.Bimodule.zero_ratio

-- Lemma 2.8 in the nonrigid target.
#check CatLib.projective_tensor_of_pairings
#check CatLib.projective_tensor_image
