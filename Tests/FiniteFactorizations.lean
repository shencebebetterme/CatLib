/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 13:59:49 +08:00
-/
module

import CatLib.TensorCategory.Factorization
import CatLib.TensorCategory.Factorization.DualConstruction
import CatLib.TensorCategory.Factorization.FromTranslations
import CatLib.TensorCategory.Factorization.InducedDual
import CatLib.TensorCategory.Factorization.FromFactorization
import CatLib.TensorCategory.Factorization.Chevalley
import CatLib.TensorCategory.Factorization.FiniteFromFunctor
import CatLib.TensorCategory.Factorization.MarkedExtension
import CatLib.TensorCategory.Factorization.Classes
import CatLib.TensorCategory.Factorization.ForwardClasses
import CatLib.TensorCategory.Factorization.InducedRestriction
import CatLib.TensorCategory.Factorization.InducedModel
import CatLib.TensorCategory.Module.MarkedLift
import CatLib.TensorCategory.Module.PullbackSquare
import CatLib.TensorCategory.Factorization.ReverseClasses
import CatLib.TensorCategory.RelativeSequence.MarkedPresentation
import CatLib.TensorCategory.Factorization.ExtensionEquivalence
import CatLib.TensorCategory.RelativeSequence.ExtensionProperties
import CatLib.TensorCategory.Module.FiberDual.Equivalence
import CatLib.TensorCategory.RelativeSequence.Ordinary.CoherentSheaves
import CatLib.TensorCategory.RelativeSequence.Ordinary.Equivariantization
import CatLib.TensorCategory.Factorization.FiberPartner
import CatLib.TensorCategory.Factorization.ExtensionPartner
import CatLib.TensorCategory.Module.FiberDual.Hopf
import CatLib.TensorCategory.Factorization.HopfEndpoints
import CatLib.TensorCategory.Factorization.SchemeFiber
import CatLib.HopfAlgebra.QuasiRep.Simultaneous
import CatLib.TensorCategory.RelativeSequence.Ordinary.QuasiHopf
import CatLib.TensorCategory.RelativeSequence.Ordinary.Double
import CatLib.TensorCategory.RelativeSequence.ExtensionAlgebra
import CatLib.TensorCategory.Factorization.ConvolutionFiber
import CatLib.TensorCategory.Factorization.SubgroupExtension
import CatLib.HopfAlgebra.QuasiRep.DualDouble
import CatLib.TensorCategory.Factorization.SchemeKernels
import CatLib.TensorCategory.Factorization.ExteriorExactness
import CatLib.TensorCategory.Factorization.IntersectionBound
import CatLib.TensorCategory.Factorization.InternalDimension
import CatLib.TensorCategory.Factorization.InternalDeligne

/-! # Exact factorizations and extensions of finite tensor categories

Tathagata Basak and Shlomo Gelaki,
[arXiv:2202.07701v2](https://arxiv.org/abs/2202.07701v2).
-/

open CatLib

-- Section 3. Trivial intersection and the projective argument.
#print axioms FiniteFactorization.Disjoint
#print axioms FiniteFactorization.Disjoint.rank
#print axioms FiniteFactorization.Disjoint.rank_pair
#print axioms FiniteFactorization.TwoSidedExact
#print axioms FiniteFactorization.TwoSidedExact.pair
#print axioms FiniteFactorization.Orbit
#print axioms FiniteFactorization.TwoSidedExact.quotient
#print axioms FiniteFactorization.simple_probe
#print axioms FiniteFactorization.unique_pair
#print axioms FiniteFactorization.simple_pair
#print axioms FiniteFactorization.cover_pair

-- Proposition 3.7 and Corollary 3.8 for trivial intersection.
#print axioms FiniteFactorization.labels
#print axioms FiniteFactorization.repIso
#print axioms FiniteFactorization.coverIso
#print axioms FiniteFactorization.orbit_iff
#print axioms FiniteFactorization.orbit_dimension
#print axioms FiniteFactorization.dimension_criterion

-- Definition 3.9, Remark 3.10 and Theorem 3.11.
#print axioms FiniteFactorization.Exact
#print axioms FiniteFactorization.Exact.reverse
#print axioms FiniteFactorization.Matching
#print axioms FiniteFactorization.Exact.matching
#print axioms SimpleProjectiveCovers.full_of_cover_maps
#print axioms SimpleProjectiveCovers.equivalence_of_matching
#print axioms FiniteFactorization.multiplication
#print axioms FiniteFactorization.lift_equivalence
#print axioms FiniteFactorization.Matching.universal
#print axioms FiniteFactorization.Matching.product
#print axioms FiniteFactorization.trivial_of_rank
#print axioms FiniteFactorization.disjoint_of_product
#print axioms FiniteFactorization.action_of_product
#print axioms FiniteFactorization.exact_of_product
#print axioms FiniteFactorization.Exact.quotient
#print axioms FiniteFactorization.criterion

-- Corollary 3.13.
#print axioms FiniteFactorization.fpDim_quotient_mem
#print axioms FiniteFactorization.fpDim_quotient_nat
#print axioms FiniteFactorization.realize
#print axioms FiniteFactorization.Exact.weakly_integral
#print axioms FiniteFactorization.Exact.integral
#print axioms FiniteFactorization.Exact.fusion
#print axioms FiniteFactorization.Exact.pointed
#print axioms FiniteFactorization.Exact.decompose
#print axioms FiniteFactorization.Exact.semisimple_pair
#print axioms FiniteFactorization.Exact.chevalley
#print axioms FiniteFactorization.tensor_equivalence
#print axioms FiniteFactorization.projective_crossing

-- Theorem 5.1 in the action and duality models of Etingof–Gelaki.
#print axioms RelativeSequence.orbit_equivalence
#print axioms RelativeSequence.Translations.embedding
#print axioms RelativeSequence.mixed_orbit
#print axioms RelativeSequence.exact_of_orbit
#print axioms RelativeSequence.regular_factors
#print axioms RelativeSequence.finite_dual_factorization
#print axioms FiniteFactorization.Exact.product
#print axioms FiniteFactorization.Exact.extends_action
#print axioms FiniteFactorization.Exact.sliceLinear
#print axioms FiniteFactorization.Exact.closed
#print axioms FiniteFactorization.Exact.regular_exact
#print axioms FiniteFactorization.dual_extension

-- Theorem 5.1. Both constructions with the dual action and translations derived.
#print axioms CatLib.RelativeSequence.dualTranslations
#print axioms CatLib.RelativeSequence.finite_dual_factorization_action
#print axioms CatLib.FiniteFactorization.dual_extension_action

-- Theorem 5.1(1). Both embeddings and all three dual models are constructed.
#print axioms CatLib.RelativeSequence.regular_dual_orbit
#print axioms CatLib.RelativeSequence.exists_finite_dual_factorization

-- Theorem 5.1(2) — induced module category and dual embedding.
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

-- Theorem 5.1(2) from the original factorization and the module over the second factor.
#print axioms CatLib.FiniteFactorization.reverseUnit
#print axioms CatLib.FiniteFactorization.reverseTensor
#print axioms CatLib.FiniteFactorization.Exact.inducedProduct
#print axioms CatLib.FiniteFactorization.inducedSlice
#print axioms CatLib.FiniteFactorization.slice_embedding
#print axioms CatLib.FiniteFactorization.induced_extends
#print axioms CatLib.FiniteFactorization.Exact.dimension_product
#print axioms CatLib.FiniteFactorization.induced_exact
#print axioms CatLib.FiniteFactorization.Exact.exists_dual_extension

-- Proposition 3.7, Corollary 3.8 and the fusion subcategories in Corollary 3.13(5).
#print axioms CatLib.FiniteFactorization.weight
#print axioms CatLib.FiniteFactorization.weight_iso
#print axioms CatLib.FiniteFactorization.weight_left
#print axioms CatLib.FiniteFactorization.weight_right
#print axioms CatLib.FiniteFactorization.pairWeight
#print axioms CatLib.FiniteFactorization.pairWeight_rows
#print axioms CatLib.FiniteFactorization.pairWeight_columns
#print axioms CatLib.FiniteFactorization.pairWeight_left
#print axioms CatLib.FiniteFactorization.pairWeight_right
#print axioms CatLib.FiniteFactorization.pairWeight_iso
#print axioms CatLib.FiniteFactorization.pairWeight_nonneg
#print axioms CatLib.FiniteFactorization.pairWeight_outside
#print axioms CatLib.FiniteFactorization.TwoSidedExact.pairWeight_add
#print axioms CatLib.FiniteFactorization.TwoSidedExact.bound
#print axioms CatLib.FiniteFactorization.TwoSidedExact.subquotient_eq
#print axioms CatLib.FiniteFactorization.TwoSidedExact.return_unit
#print axioms CatLib.FiniteFactorization.TwoSidedExact.orbit_weight
#print axioms CatLib.FiniteFactorization.orbitDim
#print axioms CatLib.FiniteFactorization.TwoSidedExact.dimension_weight
#print axioms CatLib.FiniteFactorization.FusionIntersection
#print axioms CatLib.FiniteFactorization.FusionIntersection.cover_rank
#print axioms CatLib.FiniteFactorization.intersectionDim
#print axioms CatLib.FiniteFactorization.weight_simple
#print axioms CatLib.FiniteFactorization.FusionIntersection.pair_unit
#print axioms CatLib.FiniteFactorization.FusionIntersection.unit_weight
#print axioms CatLib.FiniteFactorization.FusionIntersection.dimension
#print axioms CatLib.FiniteFactorization.FusionIntersection.criterion
#print axioms CatLib.IsTensorSubcategory.ofIso
#print axioms CatLib.IsTensorSubcategory.pullback
#print axioms CatLib.IsTensorSubcategory.restrict
#print axioms CatLib.IsTensorSubcategory.restrictFull
#print axioms CatLib.IsTensorSubcategory.restrictAdditive
#print axioms CatLib.IsTensorSubcategory.restrictMonoidal
#print axioms CatLib.IsTensorSubcategory.restrictTensor
#print axioms CatLib.FiniteFactorization.fusion_of_semisimple
#print axioms CatLib.FiniteFactorization.fusion_dimension
#print axioms CatLib.FiniteFactorization.subcategory_dimension
#print axioms CatLib.FiniteFactorization.FusionIntersection.category
#print axioms CatLib.FiniteFactorization.semisimpleObjects
#print axioms CatLib.FiniteFactorization.preserves_semisimple
#print axioms CatLib.FiniteFactorization.Exact.semisimple_factorization

-- Forward factorization from a dominant monoidal functor and the index bound.
#print axioms CatLib.RelativeSequence.finite_factorization_of_functor
#print axioms CatLib.RelativeSequence.finite_factorization_of_sequence

-- The quotient functor obtained from the exact factorization.
#print axioms CatLib.IdentityLineator.backward
#print axioms CatLib.IdentityLineator.forward
#print axioms CatLib.IdentityLineator.iso
#print axioms CatLib.IdentityLineator.backward_map
#print axioms CatLib.IdentityLineator.change
#print axioms CatLib.IdentityLineator.change_map
#print axioms CatLib.IdentityLineator.Comparison.mk
#print axioms CatLib.IdentityLineator.map
#print axioms CatLib.IdentityLineator.unitIso
#print axioms CatLib.IdentityLineator.tensorIso
#print axioms CatLib.IdentityLineator.mapExact
#print axioms CatLib.IdentityLineator.mapExact_monoidal
#print axioms CatLib.RelativeSequence.ExteriorRight.rightComparison
#print axioms CatLib.RelativeSequence.ExteriorRight.quotient
#print axioms CatLib.RelativeSequence.ExteriorRight.quotient_monoidal
#print axioms CatLib.RelativeSequence.ExteriorRight.quotient_linear
#print axioms CatLib.RelativeSequence.ExteriorRight.quotient_restriction
#print axioms CatLib.RelativeSequence.ExteriorRight.quotient_exact
#print axioms CatLib.RelativeSequence.ExteriorRight.quotient_sequence
#print axioms CatLib.RelativeSequence.ExteriorRight.FunctorPresentation
#print axioms CatLib.RelativeSequence.ExteriorRight.presentation
#print axioms CatLib.FiniteFactorization.firstFactor
#print axioms CatLib.FiniteFactorization.firstFactor_monoidal
#print axioms CatLib.FiniteFactorization.regularPair
#print axioms CatLib.FiniteFactorization.Exact.exists_dual_sequence

-- Retain the specified kernel module, including its action constraints.
#print axioms CatLib.FiniteFactorization.Exact.sliceIso
#print axioms CatLib.FiniteFactorization.Exact.jointTranslations
#print axioms CatLib.FiniteFactorization.Exact.regular_quotient
#print axioms CatLib.FiniteFactorization.Exact.marked_extension

-- Reversal on classes of factorizations.
#print axioms CatLib.FiniteFactorization.Diagram.mk
#print axioms CatLib.FiniteFactorization.Diagram.Equivalent
#print axioms CatLib.FiniteFactorization.ExFac
#print axioms CatLib.FiniteFactorization.Diagram.reverse
#print axioms CatLib.FiniteFactorization.Diagram.Equivalent.reverse
#print axioms CatLib.FiniteFactorization.reverseClasses

-- Theorem 5.1(1) on marked extension classes.
#print axioms CatLib.RelativeSequence.tensor_of_translation
#print axioms CatLib.RelativeSequence.marked_product
#print axioms CatLib.RelativeSequence.marked_factors
#print axioms CatLib.RelativeSequence.Extension.IsForward
#print axioms CatLib.RelativeSequence.Extension.transitive
#print axioms CatLib.RelativeSequence.Extension.slice_equivalence
#print axioms CatLib.RelativeSequence.Extension.forward_model
#print axioms CatLib.RelativeSequence.Extension.exists_forward
#print axioms CatLib.RelativeSequence.Extension.IsForward.compare
#print axioms CatLib.RelativeSequence.Extension.equivalent_refl
#print axioms CatLib.RelativeSequence.Extension.alpha
#print axioms CatLib.RelativeSequence.Extension.alpha_eq
#print axioms CatLib.RelativeSequence.Extension.alphaM
#print axioms CatLib.ExtensionLift.compare_arrow

-- The underlying relative product in the reverse construction.
#print axioms CatLib.FiniteFactorization.Exact.free_right
#print axioms CatLib.FiniteFactorization.right_rex
#print axioms CatLib.FiniteFactorization.Exact.induced_universal
#print axioms CatLib.FiniteFactorization.Exact.induced_orbit

-- Equivariant comparison of induced actions and their duals.
#print axioms CatLib.InducedModule.onFactor
#print axioms CatLib.InducedModule.comparison
#print axioms CatLib.InducedModule.comparison_unit
#print axioms CatLib.InducedModule.agree
#print axioms CatLib.InducedModule.extend_lineator
#print axioms CatLib.FiniteFactorization.Exact.free_regular
#print axioms CatLib.FiniteFactorization.Exact.compare_actions
#print axioms CatLib.MarkedTriangle.mark
#print axioms CatLib.MarkedTriangle.compare
#print axioms CatLib.FiniteFactorization.Induced.right
#print axioms CatLib.FiniteFactorization.Induced.orbit
#print axioms CatLib.FiniteFactorization.Induced.sliceIso
#print axioms CatLib.FiniteFactorization.Induced.freeIso
#print axioms CatLib.FiniteFactorization.Induced.compare
#print axioms CatLib.IdentityLineator.pull
#print axioms CatLib.IdentityLineator.pull_monoidal
#print axioms CatLib.IdentityLineator.pull_equivalence
#print axioms CatLib.IdentityLineator.pull_map
#print axioms CatLib.IdentityLineator.iso_naturality
#print axioms CatLib.ExtensionLift.markedOf
#print axioms CatLib.ExtensionLift.marked_square
#print axioms CatLib.IdentityLineator.pull_square_map
#print axioms CatLib.IdentityLineator.pull_square
#print axioms CatLib.IdentityLineator.pull_square_monoidal
#print axioms CatLib.FiniteFactorization.Induced

-- Theorem 5.1(2) on marked extension classes.
#print axioms CatLib.ExtensionLift.compare_sequence
#print axioms CatLib.FiniteFactorization.Induced.Represents
#print axioms CatLib.FiniteFactorization.Diagram.IsReverse
#print axioms CatLib.FiniteFactorization.Induced.Represents.compare
#print axioms CatLib.RightModules.imageLinear
#print axioms CatLib.FreeModulePresentation.transportPair
#print axioms CatLib.FiniteFactorization.Induced.ofProduct
#print axioms CatLib.FiniteFactorization.Diagram.induced
#print axioms CatLib.ExtensionLift.dualLinear
#print axioms CatLib.MarkedTriangle.square
#print axioms CatLib.FiniteFactorization.Induced.lift_full
#print axioms CatLib.FiniteFactorization.Induced.kernel_mark
#print axioms CatLib.FiniteFactorization.Induced.embedding
#print axioms CatLib.IdentityLineator.pull_assoc
#print axioms CatLib.IdentityLineator.pull_unit
#print axioms CatLib.IdentityLineator.pull_mark
#print axioms CatLib.FiniteFactorization.Induced.reverse_extension
#print axioms CatLib.FiniteFactorization.Diagram.exists_reverse
#print axioms CatLib.FiniteFactorization.Diagram.equivalent_refl
#print axioms CatLib.FiniteFactorization.Diagram.IsReverse.compare
#print axioms CatLib.FiniteFactorization.beta
#print axioms CatLib.FiniteFactorization.beta_eq
#print axioms CatLib.FiniteFactorization.betaM

-- Definition 3.1(ii) and marked extensions.
#print axioms CatLib.RelativeSequence.Extension.ofSequence
#print axioms CatLib.RelativeSequence.Extension.conditions

-- Inverse comparison with matching module and regular dual endpoints.
#print axioms CatLib.RelativeSequence.Extension.IsForward.recover
#print axioms CatLib.RelativeSequence.Extension.reverse_alpha
#print axioms CatLib.FiniteFactorization.Diagram.IsReverse.recover
#print axioms CatLib.FiniteFactorization.alpha_beta
#print axioms CatLib.RelativeSequence.Extension.factorizationEquiv

-- Corollaries 5.3 and 5.5, including the dimension field version.
#print axioms CatLib.FiniteFactorization.fpDim_nat_of_mem_bot
#print axioms CatLib.FiniteTensorCategory.DimensionsIn
#print axioms CatLib.FiniteTensorCategory.integral_iff_dimensionsIn
#print axioms CatLib.RelativeSequence.Extends.dimensionsIn
#print axioms CatLib.RelativeSequence.Extends.integral
#print axioms CatLib.RelativeSequence.Extension.dimensionsIn
#print axioms CatLib.RelativeSequence.Extension.integral
#print axioms CatLib.RelativeSequence.Extension.factors
#print axioms CatLib.RelativeSequence.Extension.chevalley

-- Corollary 5.2. The dual at a fiber functor with commutative coend.
#print axioms CatLib.MatrixCoefficient.cross
#print axioms CatLib.MatrixCoefficient.cross_basis
#print axioms CatLib.MatrixCoefficient.cross_natural
#print axioms CatLib.MatrixCoefficient.cross_unit
#print axioms CatLib.MatrixCoefficient.cross_tensor
#print axioms CatLib.MatrixCoefficient.cross_product
#print axioms CatLib.MatrixCoefficient.move
#print axioms CatLib.MatrixCoefficient.move_natural
#print axioms CatLib.MatrixCoefficient.move_unit
#print axioms CatLib.MatrixCoefficient.move_tensor
#print axioms CatLib.MatrixCoefficient.move_product
#print axioms CatLib.FiniteFiberFunctor.Dual.oplax
#print axioms CatLib.FiniteFiberFunctor.Dual.linear
#print axioms CatLib.FiniteFiberFunctor.Dual.functor
#print axioms CatLib.FiniteFiberFunctor.Dual.unitIso
#print axioms CatLib.FiniteFiberFunctor.Dual.tensorIso
#print axioms CatLib.FiniteFiberFunctor.Dual.monoidal
#print axioms CatLib.FiniteFiberFunctor.Dual.recover
#print axioms CatLib.FiniteFiberFunctor.Dual.intertwines
#print axioms CatLib.FiniteFiberFunctor.Dual.faithful
#print axioms CatLib.FiniteFiberFunctor.Dual.full
#print axioms CatLib.FiniteFiberFunctor.Dual.tensorFunctor
#print axioms CatLib.FiniteFiberFunctor.Dual.dimension
#print axioms CatLib.FiniteFiberFunctor.Dual.equivalence
#print axioms CatLib.FiniteFiberFunctor.Dual.model

-- Ordinary exact sequences and the canonical group scheme.
#print axioms CatLib.RelativeSequence.finite_dual_of_models
#print axioms CatLib.TensorExactSequence.vectors
#print axioms CatLib.TensorExactSequence.Ordinary.units
#print axioms CatLib.TensorExactSequence.Ordinary.factors
#print axioms CatLib.TensorExactSequence.Ordinary.equivalence
#print axioms CatLib.TensorExactSequence.Ordinary.restrict
#print axioms CatLib.TensorExactSequence.Ordinary.tensor
#print axioms CatLib.TensorExactSequence.Ordinary.inclusion
#print axioms CatLib.TensorExactSequence.Ordinary.coordinates
#print axioms CatLib.TensorExactSequence.Ordinary.transitive
#print axioms CatLib.TensorExactSequence.Ordinary.nonzero
#print axioms CatLib.TensorExactSequence.Ordinary.marking
#print axioms CatLib.TensorExactSequence.Ordinary.translations
#print axioms CatLib.TensorExactSequence.Ordinary.surjective
#print axioms CatLib.TensorExactSequence.Ordinary.relative
#print axioms CatLib.TensorExactSequence.Ordinary.rightModel
#print axioms CatLib.TensorExactSequence.Ordinary.factorization
#print axioms CatLib.TensorExactSequence.sheaves
#print axioms CatLib.TensorExactSequence.fiberDual
#print axioms CatLib.TensorExactSequence.sheaf_factorization

-- Corollary 5.2 for the group scheme of the given action.
#print axioms SchemeAction.Recognition.Tests.coordinates
#print axioms SchemeAction.factorization

-- Corollary 5.10 and its form for arbitrary factors with fiber functors.
#print axioms FiniteFactorization.line_equivalence
#print axioms FiniteFactorization.line_orbit
#print axioms FiniteFactorization.regular_restriction
#print axioms FiniteFactorization.pullFiber
#print axioms FiniteFactorization.Exact.fiber_partner
#print axioms FiniteFactorization.hopf_partner

-- Corollary 6.1 with arbitrary Morita representatives.
#print axioms CatLib.RelativeSequence.DualModel.Sends
#print axioms CatLib.RelativeSequence.DualModel.common_witness
#print axioms CatLib.RelativeSequence.Extension.IsForward.partners
#print axioms CatLib.RelativeSequence.Extension.factor_partner
#print axioms CatLib.RelativeSequence.Extension.marked_partner

-- Corollary 5.6. The standard fiber dual and the action on the same finite vector spaces.
#print axioms CatLib.FiniteFiberFunctor.Dual.rightModel
#print axioms CatLib.FiniteFiberFunctor.Dual.modelAlong
#print axioms CatLib.FiniteFiberFunctor.Dual.commOp
#print axioms CatLib.FiniteModuleRep.DualCoend.pairing
#print axioms CatLib.FiniteModuleRep.DualCoend.finite
#print axioms CatLib.FiniteModuleRep.DualCoend.linear
#print axioms CatLib.FiniteModuleRep.DualCoend.linear_coeff
#print axioms CatLib.FiniteModuleRep.DualCoend.linear_product
#print axioms CatLib.FiniteModuleRep.DualCoend.linear_mul
#print axioms CatLib.FiniteModuleRep.DualCoend.at_element
#print axioms CatLib.FiniteModuleRep.DualCoend.pairing_map
#print axioms CatLib.FiniteModuleRep.DualCoend.equivalence
#print axioms CatLib.FiniteModuleRep.DualCoend.coopposite
#print axioms CatLib.FiniteModuleRep.Standard.fiber
#print axioms CatLib.FiniteModuleRep.Standard.coordinates
#print axioms CatLib.FiniteModuleRep.Standard.reversed
#print axioms CatLib.FiniteModuleRep.Standard.model
#print axioms CatLib.RelativeSequence.DualModel.action_ext
#print axioms CatLib.FiniteModuleRep.Standard.evaluation

-- Corollary 5.6. Bidual and both constructions over standard vector spaces.
#print axioms CatLib.QuantumDouble.reverseEvaluation
#print axioms CatLib.QuantumDouble.reverseEvaluation_apply
#print axioms CatLib.QuantumDouble.reverseEvaluation_mul
#print axioms CatLib.QuantumDouble.reverseEvaluation_comul
#print axioms CatLib.QuantumDouble.reversedBidual
#print axioms CatLib.FiniteFactorization.Diagram.exists_reverse_at
#print axioms CatLib.FiniteModuleRep.Standard.forward
#print axioms CatLib.FiniteModuleRep.Standard.reverse

-- Corollary 5.11 for a representative trivial on the two subgroup schemes.
#print axioms CatLib.QuasiBialgebra.Character.pointValues
#print axioms CatLib.QuasiBialgebra.Character.point_pentagon
#print axioms CatLib.QuasiBialgebra.Character.point_unit
#print axioms CatLib.CoordinateCocycle.quasi
#print axioms CatLib.CoordinateCocycle.alpha
#print axioms CatLib.CoordinateCocycle.cancellation
#print axioms CatLib.CoordinateCocycle.quasiAntipode
#print axioms CatLib.CoordinateCocycle.bijective
#print axioms CatLib.FiniteModuleRep.vectorEquiv
#print axioms CatLib.FiniteModuleRep.projective_of_bijective_eval
#print axioms CatLib.FiniteModuleRep.productOfGenerators
#print axioms CatLib.QuasiBialgebra.Hom.restrict_full
#print axioms CatLib.QuasiBialgebra.Hom.restrict_tensor
#print axioms CatLib.QuasiBialgebra.pairMap
#print axioms CatLib.QuasiBialgebra.pair_eval
#print axioms CatLib.QuasiBialgebra.deligne_of_pair
#print axioms CatLib.QuasiBialgebra.exact_of_pair
#print axioms CatLib.QuasiBialgebra.forget_associator
#print axioms CatLib.QuasiBialgebra.plainMonoidal
#print axioms CatLib.QuasiBialgebra.standardFiber
#print axioms CatLib.FiniteFactorization.lineHom
#print axioms CatLib.FiniteFactorization.lineAlgebra
#print axioms CatLib.FiniteFactorization.linePresentation
#print axioms CatLib.FiniteFactorization.Exact.fiber_on_modules
#print axioms CatLib.FiniteFactorization.FiberAtLine
#print axioms CatLib.FiniteFactorization.Exact.fiber_at_line
#print axioms CatLib.CoordinateCocycle.productMap
#print axioms CatLib.CoordinateCocycle.TrivialOn
#print axioms CatLib.CoordinateCocycle.inclusion
#print axioms CatLib.CoordinateCocycle.sheaves
#print axioms CatLib.CoordinateCocycle.plain
#print axioms CatLib.CoordinateCocycle.exact
#print axioms CatLib.CoordinateCocycle.standard_fiber

-- Corollary 5.11 starting with vanishing in cohomology.
#print axioms CatLib.CoordinateCocycle.point₂
#print axioms CatLib.CoordinateCocycle.point₃
#print axioms CatLib.CoordinateCocycle.point₄
#print axioms CatLib.CoordinateCocycle.ofPoints
#print axioms CatLib.CoordinateCocycle.cochain
#print axioms CatLib.CoordinateCocycle.boundary
#print axioms CatLib.CoordinateCocycle.boundary_apply
#print axioms CatLib.CoordinateCocycle.Balanced
#print axioms CatLib.CoordinateCocycle.adjust
#print axioms CatLib.CoordinateCocycle.adjust_val
#print axioms CatLib.CoordinateCocycle.onPairs
#print axioms CatLib.CoordinateCocycle.onTriples
#print axioms CatLib.CoordinateCocycle.pull
#print axioms CatLib.CoordinateCocycle.pairs_apply
#print axioms CatLib.CoordinateCocycle.triples_apply
#print axioms CatLib.CoordinateCocycle.pull_unit
#print axioms CatLib.CoordinateCocycle.pull_mul
#print axioms CatLib.CoordinateCocycle.TrivialClassOn
#print axioms CatLib.CoordinateCocycle.balanced_of_restriction
#print axioms CatLib.CoordinateCocycle.fst
#print axioms CatLib.CoordinateCocycle.snd
#print axioms CatLib.CoordinateCocycle.fst_mul
#print axioms CatLib.CoordinateCocycle.snd_mul
#print axioms CatLib.CoordinateCocycle.subgroup_unit
#print axioms CatLib.CoordinateCocycle.proj_fst
#print axioms CatLib.CoordinateCocycle.proj_snd
#print axioms CatLib.CoordinateCocycle.proj_unit
#print axioms CatLib.CoordinateCocycle.combined
#print axioms CatLib.CoordinateCocycle.combined_apply
#print axioms CatLib.CoordinateCocycle.combined_balanced
#print axioms CatLib.CoordinateCocycle.restriction_boundary
#print axioms CatLib.CoordinateCocycle.simultaneous
#print axioms CatLib.CoordinateCocycle.fiber_of_trivial_classes

-- The standard Hopf fiber in an ordinary exact sequence and Example 5.9.
#print axioms CatLib.QuasiBialgebra.unitVector
#print axioms CatLib.QuasiBialgebra.scalar_trivial
#print axioms CatLib.QuasiBialgebra.exact_sequence
#print axioms CatLib.QuasiBialgebra.Hom.inflateMonoidal
#print axioms CatLib.QuasiBialgebra.Hom.inflate_tensor
#print axioms CatLib.QuasiBialgebra.kernelVector
#print axioms CatLib.QuasiBialgebra.kernelEquiv
#print axioms CatLib.QuasiBialgebra.kernelIso
#print axioms CatLib.QuasiBialgebra.kernelMonoidal
#print axioms CatLib.QuasiBialgebra.dual_product
#print axioms CatLib.FiniteModuleRep.Standard.ordinary_model
#print axioms CatLib.FiniteModuleRep.Standard.ordinary_factorization
#print axioms CatLib.FiniteModuleRep.Standard.ordinary_reversed
#print axioms CatLib.FiniteModuleRep.Standard.DualProduct
#print axioms CatLib.CoordinateCocycle.KernelFiber
#print axioms CatLib.CoordinateCocycle.KernelFiber.composite
#print axioms CatLib.CoordinateCocycle.KernelFiber.dimension
#print axioms CatLib.CoordinateCocycle.inflate
#print axioms CatLib.CoordinateCocycle.quotientHom
#print axioms CatLib.CoordinateCocycle.KernelFiber.point
#print axioms CatLib.CoordinateCocycle.KernelFiber.trivial
#print axioms CatLib.CoordinateCocycle.KernelFiber.sequence
#print axioms CatLib.CoordinateCocycle.KernelFiber.factorization

-- Example 5.8 for the double of every finite-dimensional cocommutative Hopf algebra.
#print axioms CatLib.QuantumDouble.dualScalar
#print axioms CatLib.QuantumDouble.cross_counit
#print axioms CatLib.QuantumDouble.dualInclusion
#print axioms CatLib.QuantumDouble.dualInclusion_right
#print axioms CatLib.QuantumDouble.dualInclusion_injective
#print axioms CatLib.QuantumDouble.dropDual
#print axioms CatLib.QuantumDouble.dropFree
#print axioms CatLib.QuantumDouble.drop_projection
#print axioms CatLib.QuantumDouble.projection_onto
#print axioms CatLib.QuantumDouble.retraction
#print axioms CatLib.QuantumDouble.retraction_left
#print axioms CatLib.QuantumDouble.retraction_surjective
#print axioms CatLib.QuantumDouble.retraction_dual
#print axioms CatLib.QuantumDouble.double_sequence
#print axioms CatLib.QuantumDouble.double_factorization
#print axioms CatLib.FiniteModuleRep.Standard.untwisted
#print axioms CatLib.FiniteModuleRep.Standard.tensor_restrict
#print axioms CatLib.FiniteModuleRep.Standard.sequence
#print axioms CatLib.FiniteModuleRep.Standard.standard_iso
#print axioms CatLib.FiniteModuleRep.Standard.DualSquare
#print axioms CatLib.FiniteModuleRep.Standard.ordinary_square
#print axioms CatLib.FiniteFactorization.relabel_tensor
#print axioms CatLib.FiniteFactorization.Exact.relabel

-- The algebra of the unit slice presents the induced module.
#print axioms CatLib.RelativeSequence.evaluate_one
#print axioms CatLib.RelativeSequence.evaluate_mul
#print axioms CatLib.RelativeSequence.slice_end
#print axioms CatLib.RelativeSequence.slice_modules
#print axioms CatLib.RelativeSequence.Extension.modules

-- The explicit convolution algebra in Examples 5.8–5.9 and Corollary 5.11.
#print axioms CatLib.ModuleInternalHom.embed
#print axioms CatLib.ModuleInternalHom.embed_eval
#print axioms CatLib.ModuleInternalHom.embed_algebra
#print axioms CatLib.ModuleInternalHom.uniqueAlgebra
#print axioms CatLib.TensorExactSequence.Ordinary.modules_of_iso
#print axioms CatLib.TensorExactSequence.Ordinary.line_modules
#print axioms CatLib.FiniteModuleRep.Standard.functional
#print axioms CatLib.FiniteModuleRep.Standard.cofreeLine
#print axioms CatLib.FiniteModuleRep.Standard.convolution
#print axioms CatLib.FiniteModuleRep.Standard.convolution_at_one
#print axioms CatLib.FiniteModuleRep.Standard.convolution_mul
#print axioms CatLib.FiniteModuleRep.Standard.convolution_one
#print axioms CatLib.FiniteModuleRep.Standard.PresentsQuotient
#print axioms CatLib.FiniteModuleRep.Standard.presents
#print axioms CatLib.FiniteModuleRep.Standard.convolutionPresentation
#print axioms CatLib.FiniteModuleRep.Standard.FiberAtConvolution
#print axioms CatLib.QuantumDouble.double_presentation
#print axioms CatLib.QuasiBialgebra.cofree_modules
#print axioms CatLib.CoordinateCocycle.KernelFiber.presentation
#print axioms CatLib.CoordinateCocycle.convolution_fiber
#print axioms CatLib.CoordinateCocycle.convolution_fiber_of_trivial_classes
#print axioms CatLib.FiniteModuleRep.cofree
#print axioms CatLib.FiniteModuleRep.cofree_ρ_apply

-- Twisted subgroup algebras, (2.5) and Corollary 6.1.
#print axioms CatLib.RightModules.mapAlgebra_subobject
#print axioms CatLib.RightModules.simple_mapAlgebra
#print axioms CatLib.RightModules.simple_map_regular
#print axioms CatLib.RightModules.simple_bimodule
#print axioms CatLib.RightModules.changeRegular
#print axioms CatLib.FiniteModuleRep.Standard.lineIso
#print axioms CatLib.FiniteModuleRep.Standard.simple_convolution
#print axioms CatLib.CoordinateCocycle.Trivialization
#print axioms CatLib.CoordinateCocycle.Trivialization.gauge
#print axioms CatLib.CoordinateCocycle.Trivialization.monoidal
#print axioms CatLib.CoordinateCocycle.Trivialization.tensor
#print axioms CatLib.CoordinateCocycle.Trivialization.algebra
#print axioms CatLib.CoordinateCocycle.Trivialization.twisted_pair
#print axioms CatLib.CoordinateCocycle.Trivialization.algebra_mul
#print axioms CatLib.CoordinateCocycle.Trivialization.algebra_one
#print axioms CatLib.CoordinateCocycle.Trivialization.simple_regular
#print axioms CatLib.CoordinateCocycle.Trivialization.module_properties
#print axioms CatLib.CoordinateCocycle.Trivialization.dual
#print axioms CatLib.CoordinateCocycle.Trivialization.extension_formula
#print axioms CatLib.RelativeSequence.DualModel.precomposition_transport
#print axioms CatLib.RelativeSequence.DualModel.precomposition_model
#print axioms CatLib.RelativeSequence.DualModel.Factors
#print axioms CatLib.RelativeSequence.DualModel.precomposition_factors
#print axioms CatLib.RelativeSequence.DualModel.BimoduleFormula
#print axioms CatLib.RelativeSequence.DualModel.bimodule_formula

-- Remark 4.3 and Example 4.5, including the dual Drinfeld double.
#print axioms CatLib.QuantumDouble.pull
#print axioms CatLib.QuantumDouble.pull_apply
#print axioms CatLib.QuantumDouble.pull_mul
#print axioms CatLib.QuantumDouble.pull_comul
#print axioms CatLib.QuantumDouble.transpose
#print axioms CatLib.QuantumDouble.transpose_onto
#print axioms CatLib.QuantumDouble.dualProjection
#print axioms CatLib.QuantumDouble.pairFactors
#print axioms CatLib.QuantumDouble.paired_projection
#print axioms CatLib.QuantumDouble.dualProjection_iff
#print axioms CatLib.QuantumDouble.ordered_injections
#print axioms CatLib.QuantumDouble.double_cross
#print axioms CatLib.QuantumDouble.double_cross_equiv
#print axioms CatLib.QuantumDouble.reverse_double_cross
#print axioms CatLib.QuantumDouble.oppositeEvaluation
#print axioms CatLib.QuantumDouble.oppositeEvaluation_apply
#print axioms CatLib.QuantumDouble.oppositeEvaluation_mul
#print axioms CatLib.QuantumDouble.oppositeEvaluation_comul
#print axioms CatLib.QuantumDouble.oppositeBidual
#print axioms CatLib.QuantumDouble.primalInclusion
#print axioms CatLib.QuantumDouble.primalInclusion_left
#print axioms CatLib.QuantumDouble.ordered_double
#print axioms CatLib.QuantumDouble.oppositeProjection
#print axioms CatLib.QuantumDouble.primalProjection
#print axioms CatLib.QuantumDouble.dual_double
#print axioms CatLib.QuantumDouble.dualDoubleDiagram
#print axioms CatLib.FiniteModuleRep.strictHom
#print axioms CatLib.FiniteModuleRep.exact_of_projection
#print axioms CatLib.FiniteModuleRep.projectionDiagram
#print axioms CatLib.QuasiBialgebra.dualProduct
#print axioms CatLib.QuasiBialgebra.dualProduct_apply
#print axioms CatLib.QuasiBialgebra.dualProduct_iff

-- Example 6.2 with fixed representation and sheaf kernels.
#print axioms CatLib.RelativeSequence.DualModel.factors_of_model
#print axioms CatLib.RelativeSequence.DualModel.fixed_kernel
#print axioms CatLib.FiniteModuleRep.Standard.fiberMorita
#print axioms CatLib.FiniteModuleRep.Standard.convolutionMorita
#print axioms CatLib.FiniteModuleRep.Standard.MixedFactors
#print axioms CatLib.FiniteModuleRep.Standard.mixed_factors
#print axioms CatLib.CoordinateCocycle.Trivialization.sheaf_kernel
#print axioms CatLib.CoordinateCocycle.ordinary
#print axioms CatLib.CoordinateCocycle.changeTensor
#print axioms CatLib.CoordinateCocycle.neutral
#print axioms CatLib.CoordinateCocycle.subgroupCocycle
#print axioms CatLib.CoordinateCocycle.Trivialization.ordinaryAlgebra
#print axioms CatLib.CoordinateCocycle.Trivialization.ordinary_simple
#print axioms CatLib.CoordinateCocycle.Trivialization.representation_kernel
#print axioms CatLib.CoordinateCocycle.subgroup_representation

-- Questions 3.4 and 3.12 under trivial intersection in arbitrary characteristic.
#print axioms CatLib.FiniteFactorization.pair_minimum
#print axioms CatLib.FiniteFactorization.stable_pair_cover
#print axioms CatLib.FiniteFactorization.stable_pair_factor
#print axioms CatLib.FiniteFactorization.pair_translate
#print axioms CatLib.FiniteFactorization.split_after_translation
#print axioms CatLib.FiniteFactorization.orbit_quotient
#print axioms CatLib.FiniteFactorization.Disjoint.simple_pair
#print axioms CatLib.FiniteFactorization.Disjoint.labels
#print axioms CatLib.FiniteFactorization.Disjoint.repIso
#print axioms CatLib.FiniteFactorization.Disjoint.pair_top
#print axioms CatLib.FiniteFactorization.Disjoint.cover_quotient
#print axioms CatLib.FiniteFactorization.Disjoint.cover_epi
#print axioms CatLib.FiniteFactorization.Disjoint.dimension_matching
#print axioms CatLib.FiniteFactorization.Matching.projective
#print axioms CatLib.FiniteFactorization.Matching.action
#print axioms CatLib.FiniteFactorization.Disjoint.automatic_exactness
#print axioms CatLib.FiniteFactorization.Disjoint.factorization_iff
#print axioms CatLib.FiniteFactorization.exterior_exact_iff
#print axioms CatLib.FiniteFactorization.Disjoint.exact_module

-- General dimension bound and exactness criterion for arbitrary intersections.
#print axioms CatLib.FiniteFactorization.pairWeight_subadditive
#print axioms CatLib.FiniteFactorization.pairWeight_bound
#print axioms CatLib.FiniteFactorization.pairWeight_subquotient_eq
#print axioms CatLib.FiniteFactorization.orbit_weight
#print axioms CatLib.FiniteFactorization.top_dimension
#print axioms CatLib.FiniteFactorization.orbit_bound
#print axioms CatLib.FiniteFactorization.projective_of_translate
#print axioms CatLib.FiniteFactorization.projective_on_orbit
#print axioms CatLib.FiniteFactorization.orbit_projective_of_eq
#print axioms CatLib.FiniteFactorization.quotient_epi
#print axioms CatLib.FiniteFactorization.quotient_regular
#print axioms CatLib.FiniteFactorization.quotient_hom
#print axioms CatLib.FiniteFactorization.unit_weight_general
#print axioms CatLib.FiniteFactorization.commonDim
#print axioms CatLib.FiniteFactorization.unit_weight
#print axioms CatLib.FiniteFactorization.intersection_orbit
#print axioms CatLib.FiniteFactorization.intersection_criterion

-- The intrinsic product category, projective covers and its dimension.
#print axioms CatLib.FiniteFactorization.orbitGenerator
#print axioms CatLib.FiniteFactorization.products
#print axioms CatLib.FiniteFactorization.products_iff
#print axioms CatLib.FiniteFactorization.finite_products
#print axioms CatLib.FiniteFactorization.pair
#print axioms CatLib.FiniteFactorization.translate_retract
#print axioms CatLib.FiniteFactorization.orbit_translate
#print axioms CatLib.FiniteFactorization.descend_to_orbit
#print axioms CatLib.FiniteFactorization.internal_projective
#print axioms CatLib.FiniteFactorization.translate
#print axioms CatLib.FiniteFactorization.translate_projective
#print axioms CatLib.FiniteFactorization.pair_projective
#print axioms CatLib.FiniteFactorization.productDim
#print axioms CatLib.FiniteFactorization.product_dimension

-- Deligne realization of the orbit for disjoint subcategories.
#print axioms CatLib.FiniteFactorization.Disjoint.internal_simple
#print axioms CatLib.FiniteFactorization.Disjoint.internal_exhaust
#print axioms CatLib.FiniteFactorization.Disjoint.internal_labels
#print axioms CatLib.FiniteFactorization.Disjoint.internal_rep
#print axioms CatLib.FiniteFactorization.Disjoint.internal_cover
#print axioms CatLib.FiniteFactorization.Disjoint.internal_deligne
