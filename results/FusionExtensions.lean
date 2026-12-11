module

public import CatLib.Symmetry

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
