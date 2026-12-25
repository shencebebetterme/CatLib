/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import CatLib.CategoryTheory.Homological.Relative.ComonadResolution
public import CatLib.CategoryTheory.Homological.Relative.HomExact
public import CatLib.FusionCategory.Rigidity.ConventionalComplex
public import CatLib.FusionCategory.Rigidity.DavydovYetter
public import CatLib.HopfAlgebra.Smash.InternalHom
public import CatLib.HopfAlgebra.Smash.Pair
public import CatLib.TensorCategory.DavydovYetter.CoendDifferential
public import CatLib.TensorCategory.DavydovYetter.ConnectingProduct
public import CatLib.TensorCategory.DavydovYetter.Cup
public import CatLib.TensorCategory.DavydovYetter.DerivationZero
public import CatLib.TensorCategory.DavydovYetter.Dimensions
public import CatLib.TensorCategory.DavydovYetter.GroupActionOrder
public import CatLib.TensorCategory.DavydovYetter.Hopf.CartierComparison
public import CatLib.TensorCategory.DavydovYetter.Hopf.DoubleCoalgebra
public import CatLib.TensorCategory.DavydovYetter.Hopf.Ext
public import CatLib.TensorCategory.DavydovYetter.Hopf.PathFormula
public import CatLib.TensorCategory.DavydovYetter.Hopf.PrincipalDimension
public import CatLib.TensorCategory.DavydovYetter.Hopf.PsiFormula
public import CatLib.TensorCategory.DavydovYetter.LeftProjection
public import CatLib.TensorCategory.DavydovYetter.ScalarClass
public import CatLib.TensorCategory.DavydovYetter.UnitCriterion
public import CatLib.TensorCategory.Exterior.Augmentation
public import CatLib.TensorCategory.Exterior.Balanced
public import CatLib.TensorCategory.Exterior.Complex
public import CatLib.TensorCategory.Exterior.Reciprocity
public import CatLib.TensorCategory.Exterior.VectorSpaces

/-! # Davydov–Yetter cohomology and relative homological algebra

Matthieu Faitg, Azat M. Gainutdinov and Christoph Schweigert (2022). [Source](https://arxiv.org/abs/2202.12287v4)

Prove the relative Ext comparison and the Yoneda product formula for general finite tensor sources, with dimension formulas and explicit models for Hopf algebras.

[Paper 35 · scope and proofs](../../docs/papers/Fusion.md#p35)
-/

open CatLib CatLib.DavydovYetter

-- §§2.1–2.2. Projectives and allowable sequences, with a comparison for arbitrary resolutions.
#check IsProjectiveRelativeTo.biprod_iff
#check IsProjectiveRelativeTo.iff_split_counit
#check IsProjectiveRelativeTo.iff_retract_free
#check IsProjectiveRelativeTo.iff_hom_exact
#check CatLib.Bar.resolution
#check CatLib.Bar.relativeExt
#check Augmented.Resolves.lifting
#check Augmented.Lifting.homotopyAt
#check Augmented.resolutionEquiv

-- The relative Yoneda product on classes, including degree zero.
#check Augmented.yoneda_classOf
#check Augmented.yonedaLinear
#check Augmented.identity_yoneda
#check Augmented.yoneda_identity
#check Augmented.yoneda_assoc
#check Augmented.zeroEquiv
#check Augmented.zeroClass_comp
#check Augmented.Resolves.shortExact
#check Augmented.Resolves.toExtension_injective
#check Augmented.Resolves.extClass_mem_range
#check Augmented.dimensionShift
#check Augmented.dimensionShift_apply

-- Example 2.3. Absolute Ext and compatibility with composition.
#check Augmented.Resolves.absolute
#check Augmented.Resolves.absoluteEquiv
#check IsProjectiveRelativeTo.iff_projective
#check CatLib.Bar.ordinaryExtOfProjectives
#check CatLib.Bar.ordinaryExtEquiv
#check Augmented.Resolves.absolute_yoneda

-- §2.4. Comonad and relative resolutions.
#check ComonadExact.iff_factor
#check ComonadExact.allowable
#check ComonadExact.of_allowable
#check ComonadExact.exact
#check Augmented.comonad_iff_relative
#check Augmented.ComonadResolves.comparison

-- §§2.2–2.3. Allowable extensions, connecting morphisms and splittings.
#check AllowableExact
#check AllowableExact.extensionClass
#check AllowableExact.toExtension_class
#check AllowableExact.exists_extensionClass
#check AllowableExact.extensionClass_eq_zero
#check AllowableExact.diagram_iff_class
#check AllowableExact.splice_zero_iff_pullback
#check AllowableExact.splice_zero_iff_pushout
#check AllowableExact.splice_ne_zero_left
#check AllowableExact.splice_ne_zero_right
#check AllowableExact.long_exact
#check AllowableExact.connect_yoneda
#check AllowableExact.postConnect_apply
#check AllowableExact.post_long_exact
#check AllowableExact.shiftEquiv
#check AllowableExact.quotientEquiv

-- Equations (14)–(19). Strings of extensions, equivalence, composition and Baer sum.
#check ExtensionPath.eta_eq_iff
#check YonedaExtSucc.etaEquiv
#check YonedaExtSucc.etaEquiv_splice
#check YonedaExtSucc.linearEquiv
#check YonedaExtSucc.realizes_add
#check YonedaExtSucc.realizes_smul
#check ExtensionPath.comparison_iff_eta
#check ExtensionPath.exists_comparison
#check ExtensionPath.ordinary

-- §2.3. Relative projective covers.
#check minimal_iff_essential
#check exists_relativeCover
#check IsRelativeCover.retract
#check IsRelativeCover.exists_iso
#check IsRelativeCover.iso_minimal_summand
#check IsRelativeCover.finrank_hom
#check IsRelativeCover.indecomposable
#check IsRelativeCover.of_free_summand
#check IsRelativeCover.kernelEquiv

-- §3.1. The projective ideal, duality, shifts and dimensions.
#check IsProjectiveRelativeTo.tensorLeft
#check IsProjectiveRelativeTo.tensorRight
#check IsProjectiveRelativeTo.rightDual
#check IsProjectiveRelativeTo.leftDual
#check Augmented.transfer
#check CatLib.Bar.rightAdjunction
#check CatLib.Bar.leftAdjunction
#check CatLib.Bar.toUnit
#check CatLib.Bar.fromUnit
#check AllowableExact.tensorQuotientFirst
#check AllowableExact.tensorQuotient
#check AllowableExact.finrank_tensor
#check AllowableExact.finrank_unit
#check AllowableExact.finrank_second_of_cover

-- Graded commutativity for the tensor unit without a braiding.
#check AllowableExact.post_anticommute
#check ExtensionPath.run_tensor
#check CatLib.Bar.graded_commutative

-- §3.2. Coefficient adjunction and the exterior complex.
#check ModuleInternalHom.orbitEquiv_tensor
#check LeftActionModules.exteriorEquiv
#check LeftActionModules.exterior_projective
#check LeftActionModules.exterior_allowable
#check LeftActionModules.exterior_resolves
#check LeftActionModules.exteriorComplexIso
#check LeftActionModules.exteriorExtEquiv

-- The relative Deligne product, free extension and Frobenius reciprocity.
#check LeftActionModules.Braided.action
#check LeftActionModules.Braided.product_action
#check LeftActionModules.Braided.balanced
#check LeftActionModules.Braided.monadIso
#check LeftActionModules.Braided.equivalence
#check LeftActionModules.Braided.adjunction
#check LeftActionModules.Braided.product_projective
#check LeftActionModules.Braided.homEquiv_apply
#check LeftActionModules.Braided.homEquiv_symm
#check LeftActionModules.Braided.productExt
#check LeftActionModules.Braided.productOrdinary
#check LeftActionModules.Braided.internalHom_exists
#check LeftActionModules.Braided.productExtFinite
#check LeftActionModules.Braided.unitInternalHom
#check LeftActionModules.Braided.augmentedExt

-- Example 2.4 and equation (11), including the multiplicities of the unit.
#check LinearEvaluation.units
#check LeftActionModules.Braided.tensorFormula
#check LeftActionModules.Braided.algebraExt

-- Remark 3.11. Realize the smash products and their restriction square.
#check CatLib.Bar.changeBothIso
#check SmashProductPresentation.smash
#check SmashProductPresentation.canonical
#check SmashProductPresentation.map_left
#check SmashProductPresentation.map_right
#check SmashProductPresentation.square
#check SmashProductPresentation.adjunction
#check SmashProductPresentation.extEquiv
#check SmashProductPresentation.pairAdjunction
#check SmashProductPresentation.pairExt
#check SmashProductPresentation.smashExt
#check SmashProductPresentation.smashExtFinite
#check LeftActionModules.Braided.swap
#check SmashProductPresentation.covariance
#check SmashProductPresentation.homEquiv
#check SmashProductPresentation.hom_action

-- The original fusion-source realization via split relative injectives.
#check forgetSplitting
#check injective_term
#check Multilinear.comparisonIso
#check Multilinear.cohomologyEquiv

-- Theorem 1 and §§4.1–4.2. Relative Ext in every degree, without semisimplicity.
#check DavydovYetter.Bar.relativeExtEquiv
#check DavydovYetter.Bar.finiteRelativeExtEquiv
#check DavydovYetter.Bar.cohomologyEquiv_classOf
#check DavydovYetter.Bar.iteratedCoendEquiv
#check DavydovYetter.Bar.coend_differential
#check DavydovYetter.Bar.projectRight
#check DavydovYetter.Bar.projectLeft
#check DavydovYetter.Bar.toUnit
#check DavydovYetter.Bar.fromUnit
#check DavydovYetter.Bar.read_projection
#check DavydovYetter.Bar.barDualityIso
#check DavydovYetter.Bar.xiIso
#check DavydovYetter.Bar.xi_apply
#check DavydovYetter.Bar.homologyMap_xi

-- Proposition 4.8 and Corollary 4.10. Extensions and positive-degree dimensions.
#check DavydovYetter.Bar.toExtension_injective
#check DavydovYetter.Bar.extClass_mem_range
#check DavydovYetter.Bar.first_vanishing
#check DavydovYetter.Bar.finite_first_vanishing
#check DavydovYetter.Bar.derivationCohomologyEquiv
#check DavydovYetter.Bar.derivation_eq_zero
#check DavydovYetter.Bar.exists_cover
#check DavydovYetter.Bar.finrank_first
#check DavydovYetter.Bar.finrank_higher
#check DavydovYetter.Bar.finrank_trivial
#check DavydovYetter.Bar.finrank_second

-- Lemma 4.16 and Corollary 4.17. The connecting morphism on representatives.
#check DavydovYetter.Bar.pull_apply
#check DavydovYetter.Bar.long_exact
#check DavydovYetter.Bar.connect_bijective
#check DavydovYetter.Bar.extensionCycle_apply
#check DavydovYetter.Bar.connect_yoneda
#check DavydovYetter.Bar.connectCycle_apply

-- §4.4. The Yoneda product, with the sign from exchanging the two blocks.
#check CatLib.Bar.extendAt_d
#check CatLib.Bar.yonedaLift
#check CatLib.Bar.liftMap_comp
#check DavydovYetter.Bar.product_formula
#check DavydovYetter.Bar.productCycle_apply
#check DavydovYetter.Bar.yoneda_classOf
#check DavydovYetter.Bar.productCycle_assoc

-- Lemma 4.11. A literal factorization requires normalization.
#check DavydovYetter.Bar.dimensionShift_apply
#check DavydovYetter.Bar.oneProduct_mod_boundary
#check DavydovYetter.Bar.normalized_representative
#check DavydovYetter.Bar.read_unitInputs_iff
#check DavydovYetter.Bar.oneProduct_iff_unitInputs
#check DavydovYetter.Bar.unitInputs_representative
#check DavydovYetter.Bar.unit_counterexample

-- Cochain algebra, left module structure and the cup product on the unit.
#check DavydovYetter.Bar.cochainProduct_apply
#check DavydovYetter.Bar.cochainProduct_d
#check DavydovYetter.Bar.cochainProduct_assoc
#check DavydovYetter.Bar.cochainProduct_one
#check DavydovYetter.Bar.one_cochainProduct
#check DavydovYetter.Bar.yoneda_one
#check DavydovYetter.Bar.one_yoneda
#check DavydovYetter.Bar.yoneda_assoc
#check DavydovYetter.Bar.xi_scalarAction
#check DavydovYetter.Bar.scalarAction_one
#check DavydovYetter.Bar.scalarAction_assoc
#check DavydovYetter.Bar.scalarAction_d
#check DavydovYetter.Bar.scalarClass_classOf
#check DavydovYetter.Bar.scalarClass_one
#check DavydovYetter.Bar.scalarClass_assoc
#check DavydovYetter.Bar.graded_commutative
#check DavydovYetter.Bar.cochainCup_apply
#check DavydovYetter.Bar.cup_classOf
#check DavydovYetter.Bar.cup_commutative
#check DavydovYetter.Bar.toExt_productCycle
#check DavydovYetter.Bar.ordinaryExtEquiv

-- Proposition 4.15. The order of the half-braiding and the scalar endomorphism.
#check DavydovYetter.Bar.scalarAction_apply
#check DavydovYetter.Bar.carry_apply
#check DavydovYetter.Bar.carry_eq_iff
#check DavydovYetter.Bar.scalarAction_of_full
#check DavydovYetter.Bar.scalarAction_identity_iff
#check DavydovYetter.Bar.GroupExample.symmetric_three

-- §5.1. Relative central objects, comodules and dual representations.
#check DavydovYetter.Hopf.coaction
#check DavydovYetter.Hopf.comm_iff
#check DavydovYetter.Hopf.equivalence_isMonoidal
#check FiniteRightComodule.representationEquivalence_isMonoidal
#check DavydovYetter.Hopf.oppositeEquiv
#check DavydovYetter.Hopf.reverse_comul
#check DavydovYetter.Hopf.moduleEquivalence
#check DavydovYetter.Hopf.moduleEquivalence_isMonoidal
#check DavydovYetter.Hopf.module_action
#check DavydovYetter.Hopf.extEquiv
#check DavydovYetter.Hopf.extEquiv_yoneda

-- §5.2. Reconstruct the double with its multiplication, coproduct and restriction.
#check DavydovYetter.Hopf.ofReverseBialgebra
#check DavydovYetter.Hopf.doubleForget
#check DavydovYetter.Hopf.double_f
#check DavydovYetter.Hopf.doubleDualIso
#check DavydovYetter.Hopf.doubleExtEquiv
#check DavydovYetter.Hopf.doubleCoaction_basis
#check DavydovYetter.Hopf.doubleSpace_mul
#check DavydovYetter.Hopf.doubleCoalgebra

-- §5.3. Evaluation on regular representations and equations (63)–(68).
#check FiniteModuleRep.adjoint_tmul
#check FiniteModuleRep.adjoint_comm_iff
#check DavydovYetter.Hopf.generatorEquiv
#check DavydovYetter.Hopf.RegularTest.value_product
#check DavydovYetter.Hopf.RegularTest.realize_d
#check DavydovYetter.Bar.nested_read
#check DavydovYetter.Hopf.psiIso
#check DavydovYetter.Hopf.psiMap_d
#check DavydovYetter.Hopf.psiMap_product
#check DavydovYetter.Hopf.psiMap_apply
#check DavydovYetter.Hopf.psi_symm
#check FiniteModuleRep.IsConjugation.invariant_iff
#check FiniteModuleRep.IsConjugation.centralizerEquiv
#check FiniteModuleRep.IsConjugation.step
#check DavydovYetter.Hopf.adjointCoordinates_action
#check DavydovYetter.Hopf.centralizerEquiv_apply
#check DavydovYetter.Hopf.powerDelta_apply
#check DavydovYetter.Hopf.powerTail_tmul
#check DavydovYetter.Hopf.centralizerEquiv_d
#check DavydovYetter.Hopf.fiberTensors_d
#check DavydovYetter.Hopf.centralizerIso
#check DavydovYetter.Hopf.cartierIso
#check DavydovYetter.Hopf.cartierComparison
#check DavydovYetter.Hopf.forgetCohomology_one_injective

-- Equations (69)–(71). The bar word and both changes of coordinates.
#check DavydovYetter.Hopf.resolution_word
#check DavydovYetter.Hopf.gamma_basis
#check DavydovYetter.Hopf.gamma_symm_basis
#check DavydovYetter.Hopf.gamma_d
#check DavydovYetter.Hopf.gamma_product
#check DavydovYetter.Hopf.gammaIso
#check DavydovYetter.Hopf.gammaClass_classOf
#check DavydovYetter.Hopf.gammaClass_yoneda

-- Equations (72)–(73). Products of extensions and comparison diagrams.
#check ExtensionPath.comparison_factorCycle
#check ExtensionPath.eta_zero_iff
#check DavydovYetter.Hopf.pathTensor_one
#check DavydovYetter.Hopf.pathTensor_snoc
#check DavydovYetter.Hopf.pathCycle_comparison
#check DavydovYetter.Hopf.pathCycle_zero_iff
#check DavydovYetter.Hopf.pathCycle_two_zero_iff
#check DavydovYetter.Hopf.pathCycle_formula
#check DavydovYetter.Hopf.exists_pathCycle

-- Lemma 5.4 and Proposition 5.5. Induction along the coproduct and the principal block.
#check FiniteModuleRep.Diagonal.induce_tmul
#check FiniteModuleRep.Diagonal.adjunction
#check FiniteModuleRep.Diagonal.induction_map
#check FiniteModuleRep.Diagonal.unit_apply
#check FiniteModuleRep.Diagonal.counit_apply
#check FiniteModuleRep.Diagonal.regularIso
#check FiniteModuleRep.Diagonal.augmentation_apply
#check FiniteModuleRep.Diagonal.block_cover_iff
#check FiniteModuleRep.Diagonal.principal_iff
#check FiniteModuleRep.Diagonal.principal_cover
#check FiniteModuleRep.Diagonal.block_dimension
#check FiniteModuleRep.Diagonal.exists_principal
#check FiniteModuleRep.Diagonal.block_multiplicity
#check FiniteModuleRep.Diagonal.principal_unique
#check FiniteModuleRep.Diagonal.other_block

-- Proposition 5.6. The algebra isomorphism, restriction, Ext and the tensorator.
#check QuantumDouble.braidingRetraction
#check QuantumDouble.paired_surjective_iff
#check QuasitriangularStructure.factorizable_iff
#check DavydovYetter.Hopf.xiEquiv
#check DavydovYetter.Hopf.xi_ofAlgebra
#check DavydovYetter.Hopf.xi_formula
#check DavydovYetter.Hopf.xi_counit
#check DavydovYetter.Hopf.xiRestriction
#check DavydovYetter.Hopf.xiForget
#check DavydovYetter.Hopf.xiUnit
#check DavydovYetter.Hopf.xiInduction
#check DavydovYetter.Hopf.xiComplexIso
#check DavydovYetter.Hopf.xiExtEquiv
#check QuasitriangularStructure.pairTwist_isTwist
#check QuasitriangularStructure.pair_intertwine
#check QuasitriangularStructure.pair_comul
#check FiniteModuleRep.Diagonal.twistedDiagonal
#check FiniteModuleRep.Diagonal.monoidal
#check FiniteModuleRep.Diagonal.inverseTensorator_tmul

-- Proposition 5.7 and Corollary 5.8. Unimodularity, self-duality and the dimension formula.
#check FiniteModuleRep.distinguished_ofCharacter
#check FiniteModuleRep.unimodular_iff
#check FiniteModuleRep.centralizes_regular_iff
#check FiniteModuleRep.unimodular_of_factorizable
#check QuasitriangularStructure.integralEquiv_action
#check QuasitriangularStructure.integralEquiv_counit
#check FiniteModuleRep.Diagonal.regularDualIso_counit
#check FiniteModuleRep.Diagonal.principal_integral
#check FiniteModuleRep.Diagonal.principal_dual_projector
#check FiniteModuleRep.Diagonal.principalDualIso_hom
#check FiniteModuleRep.Diagonal.principal_self_dual
#check SelfDualCover.unique_unit
#check SelfDualCover.quotientOfMono
#check FiniteModuleRep.Diagonal.principal_unit_rank
#check FiniteModuleRep.Diagonal.principal_unit
#check FiniteModuleRep.Diagonal.principalQuotient
#check DavydovYetter.Hopf.xiUnitExt
#check DavydovYetter.Hopf.principal_finrank
#check DavydovYetter.Hopf.exists_principal_formula
