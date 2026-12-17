/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 05:47:36 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CrossedClassification
public import CatLib.FusionCategory.Grading.CentralBraiding
public import CatLib.FusionCategory.Grading.CrossedComparisons
public import CatLib.FusionCategory.Grading.CrossedMaps

/-! # Crossed product tensor categories

César Galindo, [arXiv:0911.0881](https://arxiv.org/abs/0911.0881).
-/

open CatLib CatLib.FusionGrading

-- Section 3. Regular components, translation and the obstruction.
#check regularComponent
#check unit_image_invertible
#check strong_iff_regular
#check ModuleEquivalence.regularTwist
#check ModuleEquivalence.regularTwistIso
#check ModuleEquivalence.regularTwist_isEquivalence
#check PicardMultiplication.IsCrossed
#check InvertibleBimoduleClass.Extension.exists_crossed_iff

-- Section 4. Multiplication in homogeneous coordinates.
#check IsStrong.frame
#check Frame.chart
#check Frame.twist
#check Frame.move
#check Frame.move_natural
#check Frame.factor
#check Frame.factor_invertible
#check Frame.factorIso
#check Frame.tensorIso
#check Frame.tensorIso_natural

#check Frame.chi
#check Frame.omega
#check Frame.coordinate_product
#check Frame.coordinate_tensorHom
#check Frame.reconstruction
#check TensorGenerators.restrictExtend
#check TensorGenerators.extend_monoidal_iso
#check Presentation.gradedMapEquivalence
#check Frame.mapEquivalence
#check Frame.shift_invertible
#check Frame.shiftProduct
#check Frame.imageIso
#check Frame.imageIso_natural
#check Frame.cell_formula
#check Frame.cell_ext

-- Section 5. Braiding over the specified neutral crossing.
#check TensorGenerators.braidingEquiv
#check homogeneousBraiding
#check homogeneousBraiding_apply
#check ExtendsNeutral
#check Frame.commutative
#check Frame.Central
#check Frame.central
#check RelativeHalfBraiding.difference
#check RelativeHalfBraiding.difference_spec
#check TensorFactors.Triple.crossing
#check TensorFactors.Triple.Valid
#check TensorFactors.classification
#check Frame.braidingClassification
#check Frame.theta
#check Frame.theta_spec
#check Frame.exchangeIso
#check Frame.Tables
#check Frame.encode
#check Frame.decode_spec
#check Frame.centralClassification

-- Section 6. Recognition and classification using bimodule products.
#check InvertibleBimoduleClass.Extension.crossed_iff
#check GradedEquivalence.strong_iff
#check crossedClassification
#check crossedClassification_apply
#check crossedClassification_symm_apply
