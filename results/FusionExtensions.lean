/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 01:20:23 +08:00
-/
module

public import CatLib.FusionCategory.Grading.LiftedModels
public import CatLib.FusionCategory.Grading.LiftedClassification

public import CatLib.FusionCategory.Grading.CrossedExtensionClassification
public import CatLib.FusionCategory.Grading.CrossedNeutralObstruction

public import CatLib.FusionCategory.Grading.ExtensionClassification

public import CatLib.FusionCategory.Grading.PicardLiftedRealization

public import CatLib.FusionCategory.Grading.ComponentCriterion


public import CatLib.FusionCategory.Grading.MarkedCrossedRealization

public import CatLib.FusionCategory.Grading.PicardCrossedRealization

public import CatLib.FusionCategory.Grading.PicardSectorPullback
public import CatLib.FusionCategory.Grading.PicardAssociatorPullback
public import CatLib.FusionCategory.Grading.PicardSectorTwist

public import CatLib.FusionCategory.Grading.PicardSectorObstruction
public import CatLib.FusionCategory.Grading.PicardCrossingTensor

public import CatLib.FusionCategory.Grading.CircleObstruction
public import CatLib.FusionCategory.Grading.PicardSector
public import CatLib.FusionCategory.Morita.PicardTwist
public import CatLib.Symmetry
public import CatLib.FusionCategory.Morita.PicardConstraints

/-! # Faithful gradings, fusion extensions and cohomological obstructions -/

/-! ## Invertible bimodule categories and transport of centers -/

-- An inverse under relative tensor product identifies the right action
-- with the dual category and gives a braided equivalence of centers.
#check CatLib.InverseBimoduleCategories.globalFPDim_eq
#check CatLib.FiniteSemisimpleBimoduleCategory.HasInverse.moritaDual
#check CatLib.FiniteSemisimpleBimoduleCategory.HasInverse.morita
#check CatLib.FiniteSemisimpleBimoduleCategory.HasInverse.centerEquivalence
-- The functor F is characterized by coherent comparisons Z • m ≅ m • F(Z).
#check CatLib.FiniteSemisimpleBimoduleCategory.HasInverse.translationIso
#check CatLib.FiniteSemisimpleBimoduleCategory.HasInverse.isomorphic_iff_translation
#check CatLib.InvertibleBimoduleClass.centerTransport
#check CatLib.InvertibleBimoduleClass.centerAction
#check CatLib.InvertibleBimoduleClass.centerAction_regular
-- The invertible objects of Z(C) act as bimodule autoequivalences of M.
#check CatLib.FiniteSemisimpleBimoduleCategory.HasInverse.bimoduleEndEquivalence
#check CatLib.FiniteSemisimpleBimoduleCategory.HasInverse.bimoduleAutomorphismEquiv
#check CatLib.FiniteSemisimpleBimoduleCategory.HasInverse.exists_invertible_translation

-- Relative products compose center transport. A multiplicative family
-- supplies an actual group homomorphism into braided equivalence classes.
#check CatLib.BimoduleTensorProduct.centerEquivalence_isomorphic
#check CatLib.InvertibleBimoduleClass.IsProduct.centerAction_eq
#check CatLib.InvertibleBimoduleClass.IsMultiplicative
#check CatLib.InvertibleBimoduleClass.IsMultiplicative.centerHom
#check CatLib.InvertibleBimoduleClass.IsMultiplicative.centerHom_eq_iff

-- When the Müger center is trivial, a Picard class is determined by its
-- braided autoequivalence and every such autoequivalence occurs.
#check CatLib.PicardClasses.nondegenerateBoundaryIso
#check CatLib.PicardClasses.nondegenerateBoundaryIso_mk
#check CatLib.PicardClasses.nondegenerateBoundaryIso_mk_eq_iff
#check CatLib.PicardClasses.nondegenerateBoundaryIso_action

-- In the fusion case the boundary lifts from classes to a monoidal equivalence.
#check CatLib.PicardModule.picard_equivalent_braidedAutGroupoid
#check CatLib.PicardModule.isCategoricalGroup
#check CatLib.PicardModule.boundaryEquivalence_cls
#check CatLib.PicardModule.boundaryEquivalence_aut
#check CatLib.PicardModule.relativeProduct
#check CatLib.PicardModule.tensorHom_iff_isProductMap
#check CatLib.PicardModule.associator_iff_reassociation
#check CatLib.PicardModule.leftUnitor_iff_isProductMap
#check CatLib.PicardModule.rightUnitor_iff_isProductMap

-- Lifting group homomorphisms and constructing relative products of sectors.
#check CatLib.PicardModule.exists_monoidalLift_iff
#check CatLib.PicardModule.vadd_liftClass_iff
#check CatLib.PicardModule.exists_sectorMultiplication

/-! ## Extension cohomology -/

-- Vanishing in Mathlib's `H³(G,A)` and `H⁴(G,kˣ)` is expressed by explicit gauges.
#check CatLib.IsTwistedThreeCocycle
#check CatLib.IsTwistedThreeCocycle.cohomologyClass_eq_zero_iff
#check CatLib.IsFourCocycle
#check CatLib.IsFourCocycle.cohomologyClass_eq_zero_iff

-- A homomorphism into classes of braided tensor autoequivalences admits
-- a coherent braided action precisely when the obstruction in `H³` vanishes.
#check CatLib.BraidedAutEquivClass.obstruction₃
#check CatLib.BraidedAutEquivClass.obstruction₃_eq_zero_iff_lift

-- Once the obstruction vanishes, the comparison maps up to isomorphism
-- form a torsor under the twisted cohomology group `H²(G,Aut⊗(Id))`.
#check CatLib.BraidedAutEquivClass.Representatives.Coherent.torsor
#check CatLib.BraidedAutEquivClass.Representatives.classification_of_vanishing

-- Monodromy identifies the coefficient group with invertible objects
-- in a nondegenerate braided fusion category, in particular in `Z(C)`.
#check CatLib.TensorIdentityAut.monodromyEquiv
#check CatLib.FusionCenter.centerMonodromyEquiv
#check CatLib.BraidedAutEquivClass.invertibleCoefficients
#check CatLib.FusionCenter.obstruction₃
#check CatLib.FusionCenter.obstruction₃_eq_zero_iff_lift
#check CatLib.FusionCenter.actionTorsor
-- The same classification allows a change of the representative functors.
#check CatLib.BraidedAutEquivClass.LiftClasses
#check CatLib.FusionCenter.liftClassification_of_vanishing
#check CatLib.FusionCenter.liftTorsor
#check CatLib.FusionCenter.liftTorsor_vadd_mk

-- For bimodule classes, O₃ vanishes exactly when a coherent center
-- action implements each translation. The lift classes form an H²-torsor.
#check CatLib.InvertibleBimoduleClass.IsMultiplicative.obstruction₃
#check CatLib.InvertibleBimoduleClass.IsMultiplicative.obstruction₃_eq_zero_iff
#check CatLib.InvertibleBimoduleClass.IsMultiplicative.liftTorsor
#check CatLib.PicardMultiplication.classOf_multiplicative
#check CatLib.PicardMultiplication.obstruction₃_eq_zero_iff
#check CatLib.FusionGrading.componentCenterAction
#check CatLib.FusionGrading.componentCenterLift
#check CatLib.FusionGrading.component_obstruction₃_eq_zero

-- On a system of lifted module associators the pentagon gives a scalar
-- 4-cocycle. A rescaling solves the pentagon iff the class vanishes.
#check CatLib.FusionGrading.pentagon_rescale_iff
#check CatLib.TensorReassociation.GradedStructure.ModulePresentation.obstruction₄_eq_zero_iff
#check CatLib.TensorReassociation.GradedStructure.ModulePresentation.classification

/-! ## Graded extensions and the Brauer–Picard groupoid -/

-- For a faithful grading, multiplication realizes `C_g ⊠_(C₁) C_h ≃ C_(g*h)`
-- as bimodule categories. The inverse of `C_g` is `C_(g⁻¹)`.
#check CatLib.RestrictedTensor.bimoduleProduct
#check CatLib.FusionGrading.componentBimodule
#check CatLib.FusionGrading.componentProduct
#check CatLib.FusionGrading.componentInversePair
#check CatLib.FusionGrading.componentClass
#check CatLib.FusionGrading.componentClass_one
#check CatLib.FusionGrading.componentFactorSystem
#check CatLib.FusionGrading.component_obstruction₄_eq_zero

-- The additive envelope of homogeneous objects recovers the extension.
-- Comparisons can be tested there with the neutral identification held fixed.
#check CatLib.FusionGrading.homogeneousEquivalence
#check CatLib.FusionGrading.gradedEquivalence_over_iff

/-! ## Building a fusion category from its pieces -/

-- Duals on the neutral piece suffice. Finite semisimple fibers give
-- adjoints of translations. The unit retracts make those adjoints strong.
#check CatLib.GradedAdjoints.tensorRight_adjoints
#check CatLib.gradedRigidCategory
#check CatLib.HomogeneousSystem
#check CatLib.HomogeneousSystem.fusion
#check CatLib.HomogeneousSystem.grading
#check CatLib.HomogeneousSystem.faithful
#check CatLib.HomogeneousSystem.fiberEquivalence
#check CatLib.HomogeneousSystem.neutralEquivalence
#check CatLib.HomogeneousSystem.classification_over
-- Two systems have equivalent completions over the base iff the systems
-- themselves admit a tensor equivalence over that base preserving the tags.
#check CatLib.HomogeneousSystem.Comparison
#check CatLib.HomogeneousSystem.gradedEquivalence_iff
#check CatLib.HomogeneousSystem.gradedEquivalence_over_iff
#check CatLib.FusionGrading.reconstruct
#check CatLib.FusionGrading.reconstructNeutral

-- Here the initial multiplication has no global pentagon. The five lifted
-- edges determine the obstruction. Vanishing permits a scalar adjustment
-- with a fully faithful tensor comparison exhausting each graded component.
-- Conversely such a realization implies vanishing.
open CatLib.TensorReassociation.GradedStructure
#check ExtensionData
#check FusionRealization
#check ModulePresentation.obstruction₄_eq_zero_iff_realizable
#check ModulePresentation.extension
#check ExtensionData.marking

-- Given one correction, classify all others modulo scalar tensorators. Each
-- tensorator extends to the whole fusion category.
#check Correction.torsor
#check ExtensionData.coordinate_eq_iff
#check ExtensionData.ScalarEquivalence.extend
#check CatLib.FusionGrading.twist
#check CatLib.FusionGrading.twist_associator
#check CatLib.FusionGrading.twistEquivalence

/-! ## Realizing specified bimodule products -/

-- Start with `M₁ = B` and universal products `M_g ⊠_B M_h ≃ M_(g*h)`.
-- The products already exhibit each `M_g` as invertible.
#check CatLib.PicardMultiplication
#check CatLib.PicardMultiplication.inversePair
#check CatLib.PicardMultiplication.classOf
#check CatLib.PicardMultiplication.classOf_one

-- Linear charts identify these products with the homogeneous multiplication.
-- With a neutral tensor identification, dominance supplies the unit retracts.
open CatLib.PicardMultiplication
#check Presentation
#check NeutralTensor
#check Presentation.exists_retract
-- Both translations by the marked unit are fully faithful before correction.
#check CatLib.SchurGenerators.fullyFaithful_of_idempotent
#check NeutralTensor.cancelLeftOfDominance
#check NeutralTensor.cancelRightOfDominance
#check Presentation.extensionData
#check Presentation.obstruction₄_eq_zero_iff
#check Presentation.pieceEquivalence
#check Presentation.multiplicationIso
#check Presentation.classification

-- Extracting and realizing recovers a given faithful grading, including
-- its monoidal embedding of the degree-one category.
#check CatLib.FusionGrading.picardMultiplication
#check CatLib.FusionGrading.picardPresentation
#check CatLib.FusionGrading.picardReconstruction
#check CatLib.FusionGrading.picardReconstructionNeutral

/-! ## The two obstruction steps on bimodule categories -/

-- Start with normalized multiplicative classes. Each relative product
-- can be computed on any chosen representatives.
#check CatLib.InvertibleBimoduleClass.isProduct_of_iff
#check CatLib.InvertibleBimoduleClass.exists_picardMultiplication_iff
#check CatLib.BimoduleTensorProduct.transportEquiv

-- O₃ = 0 iff one can choose pairings with balanced associativity maps.
-- No pentagon or choice of triple-product comparison is required here.
#check CatLib.InvertibleBimoduleClass.IsMultiplicative.obstruction₃_eq_zero_iff_products
#check CatLib.InvertibleBimoduleClass.IsMultiplicative.obstruction₃_eq_zero_iff_products_on
#check CatLib.PicardMultiplication.RealizesComparisons.associative_iff_compatible
#check CatLib.PicardMultiplication.obstruction₃_eq_zero_iff_associativeProducts

-- H²(G,Inv(Z(B))) acts simply transitively on product classes.
-- Equality allows a bimodule equivalence J_g in every component.
#check AssociativeProducts
#check ProductIso
#check AssociativeProducts.classOf_eq_iff_productIso
#check AssociativeProducts.liftEquiv
#check AssociativeProducts.torsor
#check AssociativeProducts.vadd_mk

-- The four action and balancing squares force a scalar pentagon defect.
-- The resulting O₄ is independent of the reassociation and of the product
-- representative. Vanishing gives a faithful grading with marked unit fiber.
#check CompatibleReassociation
#check CompatibleReassociation.hasDefect
#check CatLib.PicardMultiplication.obstruction₄_eq
#check ProductIso.obstruction₄_congr
#check AssociativeProducts.obstruction₄
#check AssociativeProducts.obstruction₄_eq_zero_iff
#check CatLib.PicardMultiplication.obstruction₄_eq_zero_iff

-- For finite groups over the complex numbers one may take circle coefficients.
#check CatLib.PicardMultiplication.circleObstruction₄_eq_zero_iff
#check CatLib.PicardMultiplication.CoherentReassociation.circle_vadd_eq_iff
#check AssociativeProducts.extension

-- For fixed products, H³(G,kˣ) acts by rescaling the associators.
-- The quotient permits all balanced bimodule tensorators.
#check CoherentReassociation
#check CoherentReassociation.classOf_eq_iff_balanced
#check CoherentReassociation.torsor
#check CoherentReassociation.vadd_mk
#check AssociativeProducts.associatorTorsor
#check ProductIso.associatorClassesEquiv_vadd

-- With only the classes c(g) prescribed, the two successive tests use
-- any one choice of representatives. The zero locus parametrizes the
-- product classes which admit pentagons.
#check CatLib.InvertibleBimoduleClass.IsMultiplicative.obstruction₃_eq_zero_iff_classes
#check CatLib.InvertibleBimoduleClass.Extension.nonempty_iff_zero_locus
#check CatLib.InvertibleBimoduleClass.IsMultiplicative.extension_iff
#check CatLib.InvertibleBimoduleClass.IsMultiplicative.extension

/-! ## Classification by Brauer–Picard data -/

-- Over a fixed B the comparison includes the triangle of neutral functors.
#check CatLib.InvertibleBimoduleClass.Extension
#check CatLib.InvertibleBimoduleClass.Extension.nonempty_iff
#check CatLib.InvertibleBimoduleClass.Extension.system
#check CatLib.InvertibleBimoduleClass.Extension.marking
#check CatLib.InvertibleBimoduleClass.Extension.component
#check CatLib.InvertibleBimoduleClass.Extension.multiplicationIso
#check CatLib.InvertibleBimoduleClass.Extension.classification_over

-- Allowing the base to vary, extract and realize give inverse bijections
-- on classes up to degree-preserving linear tensor equivalence.
#check CatLib.FusionGrading.brauerPicardExtension
#check CatLib.FusionGrading.picard_obstruction₄_eq_zero
#check CatLib.FusionGrading.brauerPicardReconstruction
#check CatLib.FusionGrading.balancedClassification
#check CatLib.FusionGrading.brauerPicardClassification

-- For a given base B, the marking is a fully faithful tensor functor
-- with essential image C₁. Its equivalence with C₁ is constructed.
#check CatLib.FusionGrading.Model.Marking
#check CatLib.FusionGrading.Model.Marking.equivalence
#check CatLib.FusionGrading.MarkedModel.classOf_eq_iff
#check CatLib.FusionGrading.MarkedBrauerPicardData.realize_eq_iff
#check CatLib.FusionGrading.markedBrauerPicardClassification
#check CatLib.FusionGrading.markedBrauerPicardClassification_mk
#check CatLib.FusionGrading.markedBrauerPicardClassification_symm_mk

-- The four-cocycle of a Picard lift and its crossing maps
#check CatLib.BraidedAutEquivClass.LiftClasses.sectorObstruction₄
#check CatLib.BraidedAutEquivClass.LiftClasses.HasSectors.sectorObstruction₄_eq_zero_iff
#check CatLib.PicardModule.boundaryCrossing_action
#check CatLib.PicardModule.boundaryCrossing_tensor

-- Balanced products, twists and restriction of both obstruction classes
#check CatLib.PicardModule.relativeProduct_isModuleProduct
#check CatLib.PicardModule.sectorTensor_isModuleProduct
#check CatLib.PicardModule.exists_sectorTwist
#check CatLib.BraidedAutEquivClass.LiftClasses.sectorObstruction₄_comap
#check CatLib.PicardMultiplication.CoherentReassociation.comapClasses_vadd

-- The obstruction and actual crossed braidings
#check CatLib.BraidedAutEquivClass.LiftClasses.HasSectors.sectorObstruction₄_eq_zero_iff_crossed
#check CatLib.BraidedAutEquivClass.LiftClasses.HasSectors.crossed_twist
#check CatLib.BraidedAutEquivClass.LiftClasses.HasSectors.crossed_vadd_iff

-- Fixed-base extension data and crossed realizations
#check CatLib.FusionGrading.fixedBrauerPicardClassification
#check CatLib.FusionGrading.FixedExtension.realize_eq_iff
#check CatLib.BraidedAutEquivClass.LiftClasses.HasSectors.sectorObstruction₄_eq_zero_iff_associated

-- Coherent diagrams on the one-object category
#check CatLib.FusionGrading.FixedExtension.diagramEquiv
#check CatLib.FusionGrading.FixedExtension.extension_diagram
#check CatLib.FusionGrading.FixedExtension.diagram_extension

-- Balanced comparisons of marked extensions
#check CatLib.FusionGrading.FixedExtension.equivalent_of_productIso

-- Crossed sectors and the cylinder criterion for marked extensions
#check CatLib.BraidedAutEquivClass.LiftClasses.HasSectors.sectorObstruction₄_eq_zero_iff_lifted
#check CatLib.BraidedAutEquivClass.LiftClasses.exists_representing
#check CatLib.BraidedAut.nonempty_liftedExtension
#check CatLib.FusionGrading.FixedExtension.realize_eq_iff_productIso
#check CatLib.FusionGrading.FixedExtension.equivalent_iff_cylinder

-- Classification of faithful marked extensions by pointed maps
#check CatLib.FusionGrading.MarkedModel.reindexEquiv
#check CatLib.FusionGrading.pointedBrauerPicardClassification
#check CatLib.FusionGrading.extensionClassification
#check CatLib.FusionGrading.MarkedModel.extensionMap
#check CatLib.FusionGrading.MarkedModel.extensionClassification_eq_iff
#check CatLib.FusionGrading.MarkedModel.existsUnique_classifyingClass

-- Pointed classification over a braided neutral category
#check CatLib.CrossedBraiding.sectorObstruction₄_eq_zero
#check CatLib.FusionGrading.ChargedExtension.classesEquiv
#check CatLib.BraidedCrossedExtension.reindexEquiv
#check CatLib.pointedPicardClassification
#check CatLib.crossedExtensionClassification
#check CatLib.BraidedCrossedExtension.extensionMap
#check CatLib.BraidedCrossedExtension.crossedExtensionClassification_eq_iff
#check CatLib.BraidedCrossedExtension.isEquivalent_iff_common_class

-- The obstruction for a prescribed lift and equivalence of lifted models
#check CatLib.BraidedAutEquivClass.LiftClasses.exists_representing_iff
#check CatLib.BraidedAut.nonempty_liftedExtension_iff
#check CatLib.FusionGrading.ChargedExtension.RealizesLift.equivalent_iff

-- Fix the categorical lift, including its comparison with the sector action.
-- A normalized cocycle twists the actual extension. Its class gives the
-- unique translation between two points of the H³ torsor.
#check CatLib.BraidedAut.liftedExtension_torsor
#check CatLib.LiftedExtension.Presentation.classification
#check CatLib.LiftedExtension.cocycleTwist
#check CatLib.LiftedExtension.cocycleTwist_equivalent_iff
#check CatLib.LiftedExtension.classification
#check CatLib.LiftedExtension.classifiedBy_twist
#check CatLib.LiftedExtension.classification_cocycle
#check CatLib.LiftedExtension.isTwist_iff_normalized
#check CatLib.LiftedExtension.existsUnique_twist

-- The fourth k-invariant on the monoidal nerve of braided autoequivalences.
-- Taking the ratio of the short and long paths in the pentagon changes
-- the sign of the long-over-short sector obstruction.
#check CatLib.BraidedAut.isFourthKInvariant_iff
#check CatLib.BraidedAut.short_sectorObstruction₄_eq_pullback
#check CatLib.BraidedAut.isFourthObstruction_iff
#check CatLib.BraidedAut.fourth_obstruction_classification
#check CatLib.BraidedAut.isFourthObstruction_reindex_iff
#check CatLib.BraidedAut.nonempty_liftedExtension_iff_fourthPullbackULift
#check CatLib.BraidedAut.liftedExtension_torsor_reindex
#check CatLib.MonoidalSimplex.scalarULiftEquiv_fourthPullback
#check CatLib.BraidedAut.fourthObstructionULift_eq_pullback
#check CatLib.BraidedAut.fourthObstructionULift_precomp
#check CatLib.LiftedExtension.existsUnique_torsor
#check CatLib.LiftedExtension.isTwist_reindex_iff
#check CatLib.LiftedExtension.isTwistULift_cocycle_iff
#check CatLib.BraidedAut.fourth_obstruction_classification_ulift
