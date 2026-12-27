/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.FusionCategory.Grading.ExtensionClassification
public import CatLib.FusionCategory.Grading.CrossedExtensionClassification
public import CatLib.FusionCategory.Morita.PicardComparison
public import CatLib.FusionCategory.Grading.MarkedObstruction
public import CatLib.FusionCategory.Grading.LiftedModels
public import CatLib.FusionCategory.Grading.ExtensionObstructions
public import CatLib.FusionCategory.Grading.InvertibleComponents
public import CatLib.FusionCategory.Grading.MarkedClasses
public import CatLib.FusionCategory.Grading.ProductClasses
public import CatLib.FusionCategory.Grading.ProductObstruction

/-! # Fusion categories and homotopy theory

Pavel Etingof, Dmitri Nikshych and Victor Ostrik, with an appendix by Ehud Meir (2009). [Source](https://arxiv.org/abs/0909.3140v2)

Classify marked extensions by pointed maps and compare them with invertible components,
obstruction classes and torsors.

[Paper 30 · scope and proofs](../../docs/papers/Fusion.md#p30)
-/

open CatLib

-- Theorem 6.1. The balanced product sends a pair to its tensor product.
#check FusionGrading.componentProduct
#check FusionGrading.componentInversePair
-- Theorem 1.3 and §8. The H² choices precede the H⁴ obstruction.
-- When it vanishes the H³ torsor parametrizes associators.
#check InvertibleBimoduleClass.IsMultiplicative.obstruction₃_eq_zero_iff_classes
#check PicardMultiplication.AssociativeProducts.torsor
#check InvertibleBimoduleClass.IsMultiplicative.extension_iff
#check PicardMultiplication.AssociativeProducts.associatorTorsor
#check FusionGrading.markedBrauerPicardClassification

-- Pointed maps keep the chosen identification of the neutral category.
#check FusionGrading.extensionClassification
#check FusionGrading.MarkedModel.extensionClassification_eq_iff
#check FusionGrading.MarkedModel.existsUnique_classifyingClass
#check crossedExtensionClassification
#check BraidedCrossedExtension.crossedExtensionClassification_eq_iff
#check BraidedCrossedExtension.isEquivalent_iff_common_class

-- The braided case uses the Picard space even when the base is degenerate.
#check PicardModule.fundamentalGroup
#check PicardModule.second
#check PicardModule.third
#check PicardModule.higher
#check PicardModule.picard_equivalent_braidedAutGroupoid
#check BraidedAutEquivClass.LiftClasses.exists_representing_iff
#check FusionGrading.ChargedExtension.RealizesLift.equivalent_iff
