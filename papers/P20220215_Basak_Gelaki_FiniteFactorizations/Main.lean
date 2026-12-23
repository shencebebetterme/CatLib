/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 13:59:49 +08:00
-/
module

public import CatLib.TensorCategory.Factorization
public import CatLib.TensorCategory.Factorization.DualConstruction
public import CatLib.TensorCategory.Factorization.FromTranslations
public import CatLib.TensorCategory.Factorization.InducedDual
public import CatLib.TensorCategory.Factorization.FromFactorization
public import CatLib.TensorCategory.Factorization.Chevalley
public import CatLib.TensorCategory.Factorization.FiniteFromFunctor
public import CatLib.TensorCategory.Factorization.MarkedExtension
public import CatLib.TensorCategory.Factorization.Classes
public import CatLib.TensorCategory.Factorization.ForwardClasses
public import CatLib.TensorCategory.Factorization.InducedRestriction
public import CatLib.TensorCategory.Factorization.InducedModel
public import CatLib.TensorCategory.Module.MarkedLift
public import CatLib.TensorCategory.Module.PullbackSquare
public import CatLib.TensorCategory.Factorization.ReverseClasses
public import CatLib.TensorCategory.RelativeSequence.MarkedPresentation
public import CatLib.TensorCategory.Factorization.ExtensionEquivalence
public import CatLib.TensorCategory.RelativeSequence.ExtensionProperties
public import CatLib.TensorCategory.Module.FiberDual.Equivalence
public import CatLib.TensorCategory.RelativeSequence.Ordinary.CoherentSheaves
public import CatLib.TensorCategory.RelativeSequence.Ordinary.Equivariantization
public import CatLib.TensorCategory.Factorization.FiberPartner
public import CatLib.TensorCategory.Factorization.ExtensionPartner
public import CatLib.TensorCategory.Module.FiberDual.Hopf
public import CatLib.TensorCategory.Factorization.HopfEndpoints
public import CatLib.TensorCategory.Factorization.SchemeFiber
public import CatLib.HopfAlgebra.QuasiRep.Simultaneous
public import CatLib.TensorCategory.RelativeSequence.Ordinary.QuasiHopf
public import CatLib.TensorCategory.RelativeSequence.Ordinary.Double
public import CatLib.TensorCategory.RelativeSequence.ExtensionAlgebra
public import CatLib.TensorCategory.Factorization.ConvolutionFiber
public import CatLib.TensorCategory.Factorization.SubgroupExtension
public import CatLib.HopfAlgebra.QuasiRep.DualDouble
public import CatLib.TensorCategory.Factorization.SchemeKernels
public import CatLib.TensorCategory.Factorization.ExteriorExactness
public import CatLib.TensorCategory.Factorization.IntersectionBound
public import CatLib.TensorCategory.Factorization.InternalDimension
public import CatLib.TensorCategory.Factorization.InternalDeligne

/-! # Exact factorizations and extensions of finite tensor categories

Tathagata Basak and Shlomo Gelaki,
[arXiv:2202.07701v2](https://arxiv.org/abs/2202.07701v2).
-/

open CatLib

-- Section 3. Trivial intersection and the projective argument.
#check FiniteFactorization.Disjoint
#check FiniteFactorization.Disjoint.rank
#check FiniteFactorization.Disjoint.rank_pair
#check FiniteFactorization.TwoSidedExact
#check FiniteFactorization.TwoSidedExact.pair
#check FiniteFactorization.Orbit
#check FiniteFactorization.TwoSidedExact.quotient
#check FiniteFactorization.simple_probe
#check FiniteFactorization.unique_pair
#check FiniteFactorization.simple_pair
#check FiniteFactorization.cover_pair

-- Proposition 3.7 and Corollary 3.8 for trivial intersection.
#check FiniteFactorization.labels
#check FiniteFactorization.repIso
#check FiniteFactorization.coverIso
#check FiniteFactorization.orbit_iff
#check FiniteFactorization.orbit_dimension
#check FiniteFactorization.dimension_criterion

-- Definition 3.9, Remark 3.10 and Theorem 3.11.
#check FiniteFactorization.Exact
#check FiniteFactorization.Exact.reverse
#check FiniteFactorization.Matching
#check FiniteFactorization.Exact.matching
#check SimpleProjectiveCovers.full_of_cover_maps
#check SimpleProjectiveCovers.equivalence_of_matching
#check FiniteFactorization.multiplication
#check FiniteFactorization.lift_equivalence
#check FiniteFactorization.Matching.universal
#check FiniteFactorization.Matching.product
#check FiniteFactorization.trivial_of_rank
#check FiniteFactorization.disjoint_of_product
#check FiniteFactorization.action_of_product
#check FiniteFactorization.exact_of_product
#check FiniteFactorization.Exact.quotient
#check FiniteFactorization.criterion

-- Corollary 3.13.
#check FiniteFactorization.fpDim_quotient_mem
#check FiniteFactorization.fpDim_quotient_nat
#check FiniteFactorization.realize
#check FiniteFactorization.Exact.weakly_integral
#check FiniteFactorization.Exact.integral
#check FiniteFactorization.Exact.fusion
#check FiniteFactorization.Exact.pointed
#check FiniteFactorization.Exact.decompose
#check FiniteFactorization.Exact.semisimple_pair
#check FiniteFactorization.Exact.chevalley
#check FiniteFactorization.tensor_equivalence
#check FiniteFactorization.projective_crossing

-- Theorem 5.1 in the action and duality models of Etingof–Gelaki.
#check RelativeSequence.orbit_equivalence
#check RelativeSequence.Translations.embedding
#check RelativeSequence.mixed_orbit
#check RelativeSequence.exact_of_orbit
#check RelativeSequence.regular_factors
#check RelativeSequence.finite_dual_factorization
#check FiniteFactorization.Exact.product
#check FiniteFactorization.Exact.extends_action
#check FiniteFactorization.Exact.sliceLinear
#check FiniteFactorization.Exact.closed
#check FiniteFactorization.Exact.regular_exact
#check FiniteFactorization.dual_extension

-- Theorem 5.1. Both constructions with the dual action and translations derived.
#check CatLib.RelativeSequence.dualTranslations
#check CatLib.RelativeSequence.finite_dual_factorization_action
#check CatLib.FiniteFactorization.dual_extension_action

-- Theorem 5.1(1). Both embeddings and all three dual models are constructed.
#check CatLib.RelativeSequence.regular_dual_orbit
#check CatLib.RelativeSequence.exists_finite_dual_factorization

-- Theorem 5.1(2) — induced module category and dual embedding.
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

-- Theorem 5.1(2) from the original factorization and the module over the second factor.
#check CatLib.FiniteFactorization.reverseUnit
#check CatLib.FiniteFactorization.reverseTensor
#check CatLib.FiniteFactorization.Exact.inducedProduct
#check CatLib.FiniteFactorization.inducedSlice
#check CatLib.FiniteFactorization.slice_embedding
#check CatLib.FiniteFactorization.induced_extends
#check CatLib.FiniteFactorization.Exact.dimension_product
#check CatLib.FiniteFactorization.induced_exact
#check CatLib.FiniteFactorization.Exact.exists_dual_extension

-- Proposition 3.7, Corollary 3.8 and the fusion subcategories in Corollary 3.13(5).
#check CatLib.FiniteFactorization.weight
#check CatLib.FiniteFactorization.weight_iso
#check CatLib.FiniteFactorization.weight_left
#check CatLib.FiniteFactorization.weight_right
#check CatLib.FiniteFactorization.pairWeight
#check CatLib.FiniteFactorization.pairWeight_rows
#check CatLib.FiniteFactorization.pairWeight_columns
#check CatLib.FiniteFactorization.pairWeight_left
#check CatLib.FiniteFactorization.pairWeight_right
#check CatLib.FiniteFactorization.pairWeight_iso
#check CatLib.FiniteFactorization.pairWeight_nonneg
#check CatLib.FiniteFactorization.pairWeight_outside
#check CatLib.FiniteFactorization.TwoSidedExact.pairWeight_add
#check CatLib.FiniteFactorization.TwoSidedExact.bound
#check CatLib.FiniteFactorization.TwoSidedExact.subquotient_eq
#check CatLib.FiniteFactorization.TwoSidedExact.return_unit
#check CatLib.FiniteFactorization.TwoSidedExact.orbit_weight
#check CatLib.FiniteFactorization.orbitDim
#check CatLib.FiniteFactorization.TwoSidedExact.dimension_weight
#check CatLib.FiniteFactorization.FusionIntersection
#check CatLib.FiniteFactorization.FusionIntersection.cover_rank
#check CatLib.FiniteFactorization.intersectionDim
#check CatLib.FiniteFactorization.weight_simple
#check CatLib.FiniteFactorization.FusionIntersection.pair_unit
#check CatLib.FiniteFactorization.FusionIntersection.unit_weight
#check CatLib.FiniteFactorization.FusionIntersection.dimension
#check CatLib.FiniteFactorization.FusionIntersection.criterion
#check CatLib.IsTensorSubcategory.ofIso
#check CatLib.IsTensorSubcategory.pullback
#check CatLib.IsTensorSubcategory.restrict
#check CatLib.IsTensorSubcategory.restrictFull
#check CatLib.IsTensorSubcategory.restrictAdditive
#check CatLib.IsTensorSubcategory.restrictMonoidal
#check CatLib.IsTensorSubcategory.restrictTensor
#check CatLib.FiniteFactorization.fusion_of_semisimple
#check CatLib.FiniteFactorization.fusion_dimension
#check CatLib.FiniteFactorization.subcategory_dimension
#check CatLib.FiniteFactorization.FusionIntersection.category
#check CatLib.FiniteFactorization.semisimpleObjects
#check CatLib.FiniteFactorization.preserves_semisimple
#check CatLib.FiniteFactorization.Exact.semisimple_factorization

-- Forward factorization from a dominant monoidal functor and the index bound.
#check CatLib.RelativeSequence.finite_factorization_of_functor
#check CatLib.RelativeSequence.finite_factorization_of_sequence

-- The quotient functor obtained from the exact factorization.
#check CatLib.IdentityLineator.backward
#check CatLib.IdentityLineator.forward
#check CatLib.IdentityLineator.iso
#check CatLib.IdentityLineator.backward_map
#check CatLib.IdentityLineator.change
#check CatLib.IdentityLineator.change_map
#check CatLib.IdentityLineator.Comparison.mk
#check CatLib.IdentityLineator.map
#check CatLib.IdentityLineator.unitIso
#check CatLib.IdentityLineator.tensorIso
#check CatLib.IdentityLineator.mapExact
#check CatLib.IdentityLineator.mapExact_monoidal
#check CatLib.RelativeSequence.ExteriorRight.rightComparison
#check CatLib.RelativeSequence.ExteriorRight.quotient
#check CatLib.RelativeSequence.ExteriorRight.quotient_monoidal
#check CatLib.RelativeSequence.ExteriorRight.quotient_linear
#check CatLib.RelativeSequence.ExteriorRight.quotient_restriction
#check CatLib.RelativeSequence.ExteriorRight.quotient_exact
#check CatLib.RelativeSequence.ExteriorRight.quotient_sequence
#check CatLib.RelativeSequence.ExteriorRight.FunctorPresentation
#check CatLib.RelativeSequence.ExteriorRight.presentation
#check CatLib.FiniteFactorization.firstFactor
#check CatLib.FiniteFactorization.firstFactor_monoidal
#check CatLib.FiniteFactorization.regularPair
#check CatLib.FiniteFactorization.Exact.exists_dual_sequence

-- Retain the specified kernel module, including its action constraints.
#check CatLib.FiniteFactorization.Exact.sliceIso
#check CatLib.FiniteFactorization.Exact.jointTranslations
#check CatLib.FiniteFactorization.Exact.regular_quotient
#check CatLib.FiniteFactorization.Exact.marked_extension

-- Reversal on classes of factorizations.
#check CatLib.FiniteFactorization.Diagram.mk
#check CatLib.FiniteFactorization.Diagram.Equivalent
#check CatLib.FiniteFactorization.ExFac
#check CatLib.FiniteFactorization.Diagram.reverse
#check CatLib.FiniteFactorization.Diagram.Equivalent.reverse
#check CatLib.FiniteFactorization.reverseClasses

-- Theorem 5.1(1) on marked extension classes.
#check CatLib.RelativeSequence.tensor_of_translation
#check CatLib.RelativeSequence.marked_product
#check CatLib.RelativeSequence.marked_factors
#check CatLib.RelativeSequence.Extension.IsForward
#check CatLib.RelativeSequence.Extension.transitive
#check CatLib.RelativeSequence.Extension.slice_equivalence
#check CatLib.RelativeSequence.Extension.forward_model
#check CatLib.RelativeSequence.Extension.exists_forward
#check CatLib.RelativeSequence.Extension.IsForward.compare
#check CatLib.RelativeSequence.Extension.equivalent_refl
#check CatLib.RelativeSequence.Extension.alpha
#check CatLib.RelativeSequence.Extension.alpha_eq
#check CatLib.RelativeSequence.Extension.alphaM
#check CatLib.ExtensionLift.compare_arrow

-- The underlying relative product in the reverse construction.
#check CatLib.FiniteFactorization.Exact.free_right
#check CatLib.FiniteFactorization.right_rex
#check CatLib.FiniteFactorization.Exact.induced_universal
#check CatLib.FiniteFactorization.Exact.induced_orbit

-- Equivariant comparison of induced actions and their duals.
#check CatLib.InducedModule.onFactor
#check CatLib.InducedModule.comparison
#check CatLib.InducedModule.comparison_unit
#check CatLib.InducedModule.agree
#check CatLib.InducedModule.extend_lineator
#check CatLib.FiniteFactorization.Exact.free_regular
#check CatLib.FiniteFactorization.Exact.compare_actions
#check CatLib.MarkedTriangle.mark
#check CatLib.MarkedTriangle.compare
#check CatLib.FiniteFactorization.Induced.right
#check CatLib.FiniteFactorization.Induced.orbit
#check CatLib.FiniteFactorization.Induced.sliceIso
#check CatLib.FiniteFactorization.Induced.freeIso
#check CatLib.FiniteFactorization.Induced.compare
#check CatLib.IdentityLineator.pull
#check CatLib.IdentityLineator.pull_monoidal
#check CatLib.IdentityLineator.pull_equivalence
#check CatLib.IdentityLineator.pull_map
#check CatLib.IdentityLineator.iso_naturality
#check CatLib.ExtensionLift.markedOf
#check CatLib.ExtensionLift.marked_square
#check CatLib.IdentityLineator.pull_square_map
#check CatLib.IdentityLineator.pull_square
#check CatLib.IdentityLineator.pull_square_monoidal
#check CatLib.FiniteFactorization.Induced

-- Theorem 5.1(2) on marked extension classes.
#check CatLib.ExtensionLift.compare_sequence
#check CatLib.FiniteFactorization.Induced.Represents
#check CatLib.FiniteFactorization.Diagram.IsReverse
#check CatLib.FiniteFactorization.Induced.Represents.compare
#check CatLib.RightModules.imageLinear
#check CatLib.FreeModulePresentation.transportPair
#check CatLib.FiniteFactorization.Induced.ofProduct
#check CatLib.FiniteFactorization.Diagram.induced
#check CatLib.ExtensionLift.dualLinear
#check CatLib.MarkedTriangle.square
#check CatLib.FiniteFactorization.Induced.lift_full
#check CatLib.FiniteFactorization.Induced.kernel_mark
#check CatLib.FiniteFactorization.Induced.embedding
#check CatLib.IdentityLineator.pull_assoc
#check CatLib.IdentityLineator.pull_unit
#check CatLib.IdentityLineator.pull_mark
#check CatLib.FiniteFactorization.Induced.reverse_extension
#check CatLib.FiniteFactorization.Diagram.exists_reverse
#check CatLib.FiniteFactorization.Diagram.equivalent_refl
#check CatLib.FiniteFactorization.Diagram.IsReverse.compare
#check CatLib.FiniteFactorization.beta
#check CatLib.FiniteFactorization.beta_eq
#check CatLib.FiniteFactorization.betaM

-- Definition 3.1(ii) and marked extensions.
#check CatLib.RelativeSequence.Extension.ofSequence
#check CatLib.RelativeSequence.Extension.conditions

-- Inverse comparison with matching module and regular dual endpoints.
#check CatLib.RelativeSequence.Extension.IsForward.recover
#check CatLib.RelativeSequence.Extension.reverse_alpha
#check CatLib.FiniteFactorization.Diagram.IsReverse.recover
#check CatLib.FiniteFactorization.alpha_beta
#check CatLib.RelativeSequence.Extension.factorizationEquiv

-- Corollaries 5.3 and 5.5, including the dimension field version.
#check CatLib.FiniteFactorization.fpDim_nat_of_mem_bot
#check CatLib.FiniteTensorCategory.DimensionsIn
#check CatLib.FiniteTensorCategory.integral_iff_dimensionsIn
#check CatLib.RelativeSequence.Extends.dimensionsIn
#check CatLib.RelativeSequence.Extends.integral
#check CatLib.RelativeSequence.Extension.dimensionsIn
#check CatLib.RelativeSequence.Extension.integral
#check CatLib.RelativeSequence.Extension.factors
#check CatLib.RelativeSequence.Extension.chevalley

-- Corollary 5.2. The dual at a fiber functor with commutative coend.
#check CatLib.MatrixCoefficient.cross
#check CatLib.MatrixCoefficient.cross_basis
#check CatLib.MatrixCoefficient.cross_natural
#check CatLib.MatrixCoefficient.cross_unit
#check CatLib.MatrixCoefficient.cross_tensor
#check CatLib.MatrixCoefficient.cross_product
#check CatLib.MatrixCoefficient.move
#check CatLib.MatrixCoefficient.move_natural
#check CatLib.MatrixCoefficient.move_unit
#check CatLib.MatrixCoefficient.move_tensor
#check CatLib.MatrixCoefficient.move_product
#check CatLib.FiniteFiberFunctor.Dual.oplax
#check CatLib.FiniteFiberFunctor.Dual.linear
#check CatLib.FiniteFiberFunctor.Dual.functor
#check CatLib.FiniteFiberFunctor.Dual.unitIso
#check CatLib.FiniteFiberFunctor.Dual.tensorIso
#check CatLib.FiniteFiberFunctor.Dual.monoidal
#check CatLib.FiniteFiberFunctor.Dual.recover
#check CatLib.FiniteFiberFunctor.Dual.intertwines
#check CatLib.FiniteFiberFunctor.Dual.faithful
#check CatLib.FiniteFiberFunctor.Dual.full
#check CatLib.FiniteFiberFunctor.Dual.tensorFunctor
#check CatLib.FiniteFiberFunctor.Dual.dimension
#check CatLib.FiniteFiberFunctor.Dual.equivalence
#check CatLib.FiniteFiberFunctor.Dual.model

-- Ordinary exact sequences and the canonical group scheme.
#check CatLib.RelativeSequence.finite_dual_of_models
#check CatLib.TensorExactSequence.vectors
#check CatLib.TensorExactSequence.Ordinary.units
#check CatLib.TensorExactSequence.Ordinary.factors
#check CatLib.TensorExactSequence.Ordinary.equivalence
#check CatLib.TensorExactSequence.Ordinary.restrict
#check CatLib.TensorExactSequence.Ordinary.tensor
#check CatLib.TensorExactSequence.Ordinary.inclusion
#check CatLib.TensorExactSequence.Ordinary.coordinates
#check CatLib.TensorExactSequence.Ordinary.transitive
#check CatLib.TensorExactSequence.Ordinary.nonzero
#check CatLib.TensorExactSequence.Ordinary.marking
#check CatLib.TensorExactSequence.Ordinary.translations
#check CatLib.TensorExactSequence.Ordinary.surjective
#check CatLib.TensorExactSequence.Ordinary.relative
#check CatLib.TensorExactSequence.Ordinary.rightModel
#check CatLib.TensorExactSequence.Ordinary.factorization
#check CatLib.TensorExactSequence.sheaves
#check CatLib.TensorExactSequence.fiberDual
#check CatLib.TensorExactSequence.sheaf_factorization

-- Corollary 5.2 for the group scheme of the given action.
#check SchemeAction.Recognition.Tests.coordinates
#check SchemeAction.factorization

-- Corollary 5.10 and its form for arbitrary factors with fiber functors.
#check FiniteFactorization.line_equivalence
#check FiniteFactorization.line_orbit
#check FiniteFactorization.regular_restriction
#check FiniteFactorization.pullFiber
#check FiniteFactorization.Exact.fiber_partner
#check FiniteFactorization.hopf_partner

-- Corollary 6.1 with arbitrary Morita representatives.
#check CatLib.RelativeSequence.DualModel.Sends
#check CatLib.RelativeSequence.DualModel.common_witness
#check CatLib.RelativeSequence.Extension.IsForward.partners
#check CatLib.RelativeSequence.Extension.factor_partner
#check CatLib.RelativeSequence.Extension.marked_partner

-- Corollary 5.6. The standard fiber dual and the action on the same finite vector spaces.
#check CatLib.FiniteFiberFunctor.Dual.rightModel
#check CatLib.FiniteFiberFunctor.Dual.modelAlong
#check CatLib.FiniteFiberFunctor.Dual.commOp
#check CatLib.FiniteModuleRep.DualCoend.pairing
#check CatLib.FiniteModuleRep.DualCoend.finite
#check CatLib.FiniteModuleRep.DualCoend.linear
#check CatLib.FiniteModuleRep.DualCoend.linear_coeff
#check CatLib.FiniteModuleRep.DualCoend.linear_product
#check CatLib.FiniteModuleRep.DualCoend.linear_mul
#check CatLib.FiniteModuleRep.DualCoend.at_element
#check CatLib.FiniteModuleRep.DualCoend.pairing_map
#check CatLib.FiniteModuleRep.DualCoend.equivalence
#check CatLib.FiniteModuleRep.DualCoend.coopposite
#check CatLib.FiniteModuleRep.Standard.fiber
#check CatLib.FiniteModuleRep.Standard.coordinates
#check CatLib.FiniteModuleRep.Standard.reversed
#check CatLib.FiniteModuleRep.Standard.model
#check CatLib.RelativeSequence.DualModel.action_ext
#check CatLib.FiniteModuleRep.Standard.evaluation

-- Corollary 5.6. Bidual and both constructions over standard vector spaces.
#check CatLib.QuantumDouble.reverseEvaluation
#check CatLib.QuantumDouble.reverseEvaluation_apply
#check CatLib.QuantumDouble.reverseEvaluation_mul
#check CatLib.QuantumDouble.reverseEvaluation_comul
#check CatLib.QuantumDouble.reversedBidual
#check CatLib.FiniteFactorization.Diagram.exists_reverse_at
#check CatLib.FiniteModuleRep.Standard.forward
#check CatLib.FiniteModuleRep.Standard.reverse

-- Corollary 5.11 for a representative trivial on the two subgroup schemes.
#check CatLib.QuasiBialgebra.Character.pointValues
#check CatLib.QuasiBialgebra.Character.point_pentagon
#check CatLib.QuasiBialgebra.Character.point_unit
#check CatLib.CoordinateCocycle.quasi
#check CatLib.CoordinateCocycle.alpha
#check CatLib.CoordinateCocycle.cancellation
#check CatLib.CoordinateCocycle.quasiAntipode
#check CatLib.CoordinateCocycle.bijective
#check CatLib.FiniteModuleRep.vectorEquiv
#check CatLib.FiniteModuleRep.projective_of_bijective_eval
#check CatLib.FiniteModuleRep.productOfGenerators
#check CatLib.QuasiBialgebra.Hom.restrict_full
#check CatLib.QuasiBialgebra.Hom.restrict_tensor
#check CatLib.QuasiBialgebra.pairMap
#check CatLib.QuasiBialgebra.pair_eval
#check CatLib.QuasiBialgebra.deligne_of_pair
#check CatLib.QuasiBialgebra.exact_of_pair
#check CatLib.QuasiBialgebra.forget_associator
#check CatLib.QuasiBialgebra.plainMonoidal
#check CatLib.QuasiBialgebra.standardFiber
#check CatLib.FiniteFactorization.lineHom
#check CatLib.FiniteFactorization.lineAlgebra
#check CatLib.FiniteFactorization.linePresentation
#check CatLib.FiniteFactorization.Exact.fiber_on_modules
#check CatLib.FiniteFactorization.FiberAtLine
#check CatLib.FiniteFactorization.Exact.fiber_at_line
#check CatLib.CoordinateCocycle.productMap
#check CatLib.CoordinateCocycle.TrivialOn
#check CatLib.CoordinateCocycle.inclusion
#check CatLib.CoordinateCocycle.sheaves
#check CatLib.CoordinateCocycle.plain
#check CatLib.CoordinateCocycle.exact
#check CatLib.CoordinateCocycle.standard_fiber

-- Corollary 5.11 starting with vanishing in cohomology.
#check CatLib.CoordinateCocycle.point₂
#check CatLib.CoordinateCocycle.point₃
#check CatLib.CoordinateCocycle.point₄
#check CatLib.CoordinateCocycle.ofPoints
#check CatLib.CoordinateCocycle.cochain
#check CatLib.CoordinateCocycle.boundary
#check CatLib.CoordinateCocycle.boundary_apply
#check CatLib.CoordinateCocycle.Balanced
#check CatLib.CoordinateCocycle.adjust
#check CatLib.CoordinateCocycle.adjust_val
#check CatLib.CoordinateCocycle.onPairs
#check CatLib.CoordinateCocycle.onTriples
#check CatLib.CoordinateCocycle.pull
#check CatLib.CoordinateCocycle.pairs_apply
#check CatLib.CoordinateCocycle.triples_apply
#check CatLib.CoordinateCocycle.pull_unit
#check CatLib.CoordinateCocycle.pull_mul
#check CatLib.CoordinateCocycle.TrivialClassOn
#check CatLib.CoordinateCocycle.balanced_of_restriction
#check CatLib.CoordinateCocycle.fst
#check CatLib.CoordinateCocycle.snd
#check CatLib.CoordinateCocycle.fst_mul
#check CatLib.CoordinateCocycle.snd_mul
#check CatLib.CoordinateCocycle.subgroup_unit
#check CatLib.CoordinateCocycle.proj_fst
#check CatLib.CoordinateCocycle.proj_snd
#check CatLib.CoordinateCocycle.proj_unit
#check CatLib.CoordinateCocycle.combined
#check CatLib.CoordinateCocycle.combined_apply
#check CatLib.CoordinateCocycle.combined_balanced
#check CatLib.CoordinateCocycle.restriction_boundary
#check CatLib.CoordinateCocycle.simultaneous
#check CatLib.CoordinateCocycle.fiber_of_trivial_classes

-- The standard Hopf fiber in an ordinary exact sequence and Example 5.9.
#check CatLib.QuasiBialgebra.unitVector
#check CatLib.QuasiBialgebra.scalar_trivial
#check CatLib.QuasiBialgebra.exact_sequence
#check CatLib.QuasiBialgebra.Hom.inflateMonoidal
#check CatLib.QuasiBialgebra.Hom.inflate_tensor
#check CatLib.QuasiBialgebra.kernelVector
#check CatLib.QuasiBialgebra.kernelEquiv
#check CatLib.QuasiBialgebra.kernelIso
#check CatLib.QuasiBialgebra.kernelMonoidal
#check CatLib.QuasiBialgebra.dual_product
#check CatLib.FiniteModuleRep.Standard.ordinary_model
#check CatLib.FiniteModuleRep.Standard.ordinary_factorization
#check CatLib.FiniteModuleRep.Standard.ordinary_reversed
#check CatLib.FiniteModuleRep.Standard.DualProduct
#check CatLib.CoordinateCocycle.KernelFiber
#check CatLib.CoordinateCocycle.KernelFiber.composite
#check CatLib.CoordinateCocycle.KernelFiber.dimension
#check CatLib.CoordinateCocycle.inflate
#check CatLib.CoordinateCocycle.quotientHom
#check CatLib.CoordinateCocycle.KernelFiber.point
#check CatLib.CoordinateCocycle.KernelFiber.trivial
#check CatLib.CoordinateCocycle.KernelFiber.sequence
#check CatLib.CoordinateCocycle.KernelFiber.factorization

-- Example 5.8 for the double of every finite-dimensional cocommutative Hopf algebra.
#check CatLib.QuantumDouble.dualScalar
#check CatLib.QuantumDouble.cross_counit
#check CatLib.QuantumDouble.dualInclusion
#check CatLib.QuantumDouble.dualInclusion_right
#check CatLib.QuantumDouble.dualInclusion_injective
#check CatLib.QuantumDouble.dropDual
#check CatLib.QuantumDouble.dropFree
#check CatLib.QuantumDouble.drop_projection
#check CatLib.QuantumDouble.projection_onto
#check CatLib.QuantumDouble.retraction
#check CatLib.QuantumDouble.retraction_left
#check CatLib.QuantumDouble.retraction_surjective
#check CatLib.QuantumDouble.retraction_dual
#check CatLib.QuantumDouble.double_sequence
#check CatLib.QuantumDouble.double_factorization
#check CatLib.FiniteModuleRep.Standard.untwisted
#check CatLib.FiniteModuleRep.Standard.tensor_restrict
#check CatLib.FiniteModuleRep.Standard.sequence
#check CatLib.FiniteModuleRep.Standard.standard_iso
#check CatLib.FiniteModuleRep.Standard.DualSquare
#check CatLib.FiniteModuleRep.Standard.ordinary_square
#check CatLib.FiniteFactorization.relabel_tensor
#check CatLib.FiniteFactorization.Exact.relabel

-- The algebra of the unit slice presents the induced module.
#check CatLib.RelativeSequence.evaluate_one
#check CatLib.RelativeSequence.evaluate_mul
#check CatLib.RelativeSequence.slice_end
#check CatLib.RelativeSequence.slice_modules
#check CatLib.RelativeSequence.Extension.modules

-- The explicit convolution algebra in Examples 5.8–5.9 and Corollary 5.11.
#check CatLib.ModuleInternalHom.embed
#check CatLib.ModuleInternalHom.embed_eval
#check CatLib.ModuleInternalHom.embed_algebra
#check CatLib.ModuleInternalHom.uniqueAlgebra
#check CatLib.TensorExactSequence.Ordinary.modules_of_iso
#check CatLib.TensorExactSequence.Ordinary.line_modules
#check CatLib.FiniteModuleRep.Standard.functional
#check CatLib.FiniteModuleRep.Standard.cofreeLine
#check CatLib.FiniteModuleRep.Standard.convolution
#check CatLib.FiniteModuleRep.Standard.convolution_at_one
#check CatLib.FiniteModuleRep.Standard.convolution_mul
#check CatLib.FiniteModuleRep.Standard.convolution_one
#check CatLib.FiniteModuleRep.Standard.PresentsQuotient
#check CatLib.FiniteModuleRep.Standard.presents
#check CatLib.FiniteModuleRep.Standard.convolutionPresentation
#check CatLib.FiniteModuleRep.Standard.FiberAtConvolution
#check CatLib.QuantumDouble.double_presentation
#check CatLib.QuasiBialgebra.cofree_modules
#check CatLib.CoordinateCocycle.KernelFiber.presentation
#check CatLib.CoordinateCocycle.convolution_fiber
#check CatLib.CoordinateCocycle.convolution_fiber_of_trivial_classes
#check CatLib.FiniteModuleRep.cofree
#check CatLib.FiniteModuleRep.cofree_ρ_apply

-- Twisted subgroup algebras, (2.5) and Corollary 6.1.
#check CatLib.RightModules.mapAlgebra_subobject
#check CatLib.RightModules.simple_mapAlgebra
#check CatLib.RightModules.simple_map_regular
#check CatLib.RightModules.simple_bimodule
#check CatLib.RightModules.changeRegular
#check CatLib.FiniteModuleRep.Standard.lineIso
#check CatLib.FiniteModuleRep.Standard.simple_convolution
#check CatLib.CoordinateCocycle.Trivialization
#check CatLib.CoordinateCocycle.Trivialization.gauge
#check CatLib.CoordinateCocycle.Trivialization.monoidal
#check CatLib.CoordinateCocycle.Trivialization.tensor
#check CatLib.CoordinateCocycle.Trivialization.algebra
#check CatLib.CoordinateCocycle.Trivialization.twisted_pair
#check CatLib.CoordinateCocycle.Trivialization.algebra_mul
#check CatLib.CoordinateCocycle.Trivialization.algebra_one
#check CatLib.CoordinateCocycle.Trivialization.simple_regular
#check CatLib.CoordinateCocycle.Trivialization.module_properties
#check CatLib.CoordinateCocycle.Trivialization.dual
#check CatLib.CoordinateCocycle.Trivialization.extension_formula
#check CatLib.RelativeSequence.DualModel.precomposition_transport
#check CatLib.RelativeSequence.DualModel.precomposition_model
#check CatLib.RelativeSequence.DualModel.Factors
#check CatLib.RelativeSequence.DualModel.precomposition_factors
#check CatLib.RelativeSequence.DualModel.BimoduleFormula
#check CatLib.RelativeSequence.DualModel.bimodule_formula

-- Remark 4.3 and Example 4.5, including the dual Drinfeld double.
#check CatLib.QuantumDouble.pull
#check CatLib.QuantumDouble.pull_apply
#check CatLib.QuantumDouble.pull_mul
#check CatLib.QuantumDouble.pull_comul
#check CatLib.QuantumDouble.transpose
#check CatLib.QuantumDouble.transpose_onto
#check CatLib.QuantumDouble.dualProjection
#check CatLib.QuantumDouble.pairFactors
#check CatLib.QuantumDouble.paired_projection
#check CatLib.QuantumDouble.dualProjection_iff
#check CatLib.QuantumDouble.ordered_injections
#check CatLib.QuantumDouble.double_cross
#check CatLib.QuantumDouble.double_cross_equiv
#check CatLib.QuantumDouble.reverse_double_cross
#check CatLib.QuantumDouble.oppositeEvaluation
#check CatLib.QuantumDouble.oppositeEvaluation_apply
#check CatLib.QuantumDouble.oppositeEvaluation_mul
#check CatLib.QuantumDouble.oppositeEvaluation_comul
#check CatLib.QuantumDouble.oppositeBidual
#check CatLib.QuantumDouble.primalInclusion
#check CatLib.QuantumDouble.primalInclusion_left
#check CatLib.QuantumDouble.ordered_double
#check CatLib.QuantumDouble.oppositeProjection
#check CatLib.QuantumDouble.primalProjection
#check CatLib.QuantumDouble.dual_double
#check CatLib.QuantumDouble.dualDoubleDiagram
#check CatLib.FiniteModuleRep.strictHom
#check CatLib.FiniteModuleRep.exact_of_projection
#check CatLib.FiniteModuleRep.projectionDiagram
#check CatLib.QuasiBialgebra.dualProduct
#check CatLib.QuasiBialgebra.dualProduct_apply
#check CatLib.QuasiBialgebra.dualProduct_iff

-- Example 6.2 with fixed representation and sheaf kernels.
#check CatLib.RelativeSequence.DualModel.factors_of_model
#check CatLib.RelativeSequence.DualModel.fixed_kernel
#check CatLib.FiniteModuleRep.Standard.fiberMorita
#check CatLib.FiniteModuleRep.Standard.convolutionMorita
#check CatLib.FiniteModuleRep.Standard.MixedFactors
#check CatLib.FiniteModuleRep.Standard.mixed_factors
#check CatLib.CoordinateCocycle.Trivialization.sheaf_kernel
#check CatLib.CoordinateCocycle.ordinary
#check CatLib.CoordinateCocycle.changeTensor
#check CatLib.CoordinateCocycle.neutral
#check CatLib.CoordinateCocycle.subgroupCocycle
#check CatLib.CoordinateCocycle.Trivialization.ordinaryAlgebra
#check CatLib.CoordinateCocycle.Trivialization.ordinary_simple
#check CatLib.CoordinateCocycle.Trivialization.representation_kernel
#check CatLib.CoordinateCocycle.subgroup_representation

-- Questions 3.4 and 3.12 under trivial intersection in arbitrary characteristic.
#check CatLib.FiniteFactorization.pair_minimum
#check CatLib.FiniteFactorization.stable_pair_cover
#check CatLib.FiniteFactorization.stable_pair_factor
#check CatLib.FiniteFactorization.pair_translate
#check CatLib.FiniteFactorization.split_after_translation
#check CatLib.FiniteFactorization.orbit_quotient
#check CatLib.FiniteFactorization.Disjoint.simple_pair
#check CatLib.FiniteFactorization.Disjoint.labels
#check CatLib.FiniteFactorization.Disjoint.repIso
#check CatLib.FiniteFactorization.Disjoint.pair_top
#check CatLib.FiniteFactorization.Disjoint.cover_quotient
#check CatLib.FiniteFactorization.Disjoint.cover_epi
#check CatLib.FiniteFactorization.Disjoint.dimension_matching
#check CatLib.FiniteFactorization.Matching.projective
#check CatLib.FiniteFactorization.Matching.action
#check CatLib.FiniteFactorization.Disjoint.automatic_exactness
#check CatLib.FiniteFactorization.Disjoint.factorization_iff
#check CatLib.FiniteFactorization.exterior_exact_iff
#check CatLib.FiniteFactorization.Disjoint.exact_module

-- General dimension bound and exactness criterion for arbitrary intersections.
#check CatLib.FiniteFactorization.pairWeight_subadditive
#check CatLib.FiniteFactorization.pairWeight_bound
#check CatLib.FiniteFactorization.pairWeight_subquotient_eq
#check CatLib.FiniteFactorization.orbit_weight
#check CatLib.FiniteFactorization.top_dimension
#check CatLib.FiniteFactorization.orbit_bound
#check CatLib.FiniteFactorization.projective_of_translate
#check CatLib.FiniteFactorization.projective_on_orbit
#check CatLib.FiniteFactorization.orbit_projective_of_eq
#check CatLib.FiniteFactorization.quotient_epi
#check CatLib.FiniteFactorization.quotient_regular
#check CatLib.FiniteFactorization.quotient_hom
#check CatLib.FiniteFactorization.unit_weight_general
#check CatLib.FiniteFactorization.commonDim
#check CatLib.FiniteFactorization.unit_weight
#check CatLib.FiniteFactorization.intersection_orbit
#check CatLib.FiniteFactorization.intersection_criterion

-- The intrinsic product category, projective covers and its dimension.
#check CatLib.FiniteFactorization.orbitGenerator
#check CatLib.FiniteFactorization.products
#check CatLib.FiniteFactorization.products_iff
#check CatLib.FiniteFactorization.finite_products
#check CatLib.FiniteFactorization.pair
#check CatLib.FiniteFactorization.translate_retract
#check CatLib.FiniteFactorization.orbit_translate
#check CatLib.FiniteFactorization.descend_to_orbit
#check CatLib.FiniteFactorization.internal_projective
#check CatLib.FiniteFactorization.translate
#check CatLib.FiniteFactorization.translate_projective
#check CatLib.FiniteFactorization.pair_projective
#check CatLib.FiniteFactorization.productDim
#check CatLib.FiniteFactorization.product_dimension

-- Deligne realization of the orbit for disjoint subcategories.
#check CatLib.FiniteFactorization.Disjoint.internal_simple
#check CatLib.FiniteFactorization.Disjoint.internal_exhaust
#check CatLib.FiniteFactorization.Disjoint.internal_labels
#check CatLib.FiniteFactorization.Disjoint.internal_rep
#check CatLib.FiniteFactorization.Disjoint.internal_cover
#check CatLib.FiniteFactorization.Disjoint.internal_deligne
