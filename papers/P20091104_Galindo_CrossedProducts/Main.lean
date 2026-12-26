/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 05:47:36 +08:00
-/
module

public import CatLib.FusionCategory.Grading.CrossedClassification
public import CatLib.FusionCategory.Grading.RegularComponent
public import CatLib.FusionCategory.Grading.CentralBraiding
public import CatLib.FusionCategory.Grading.CrossedComparisons
public import CatLib.FusionCategory.Grading.CrossedMaps
public import CatLib.FusionCategory.Grading.CentralMixedHexagon
public import CatLib.FusionCategory.Grading.CentralLineHexagons
public import CatLib.FusionCategory.Grading.GeneratorHalfBraiding
public import CatLib.FusionCategory.Grading.CentralBraidingCriterion
public import CatLib.FusionCategory.Grading.OuterPentagon
public import CatLib.FusionCategory.Grading.CoherentOuterAction
public import CatLib.CategoryTheory.Monoidal.CrossedSystemReassociation
public import CatLib.CategoryTheory.Monoidal.CrossedSystemNaturality
public import CatLib.FusionCategory.Grading.CrossedSystemRealization
public import CatLib.FusionCategory.Grading.CrossedAssembly
public import CatLib.FusionCategory.Grading.CrossedSystemMaps
public import CatLib.FusionCategory.Grading.CrossedSystemMapCells
public import CatLib.FusionCategory.Grading.CrossedSystemFrame
public import CatLib.FusionCategory.Grading.CrossedBiequivalence
public import CatLib.CategoryTheory.Monoidal.CrossedSystemNeutralAction
public import CatLib.CategoryTheory.Monoidal.CrossedSystemActionLaws
public import CatLib.FusionCategory.Grading.CrossedSystemGenerators
public import CatLib.TensorCategory.Grading.Crossed.Exact
public import CatLib.TensorCategory.Grading.Crossed.Neutral
public import CatLib.TensorCategory.Center.RelativeInverse
public import CatLib.TensorCategory.Grading.Crossed.Fusion
public import CatLib.TensorCategory.Grading.Crossed.Obstruction.Class

/-! # Crossed product tensor categories

César Galindo, [arXiv:0911.0881](https://arxiv.org/abs/0911.0881).
-/

open CatLib CatLib.FusionGrading CatLib.LinearGrading

-- Section 3. Regular components, translation and the obstruction.
#check FusionGrading.regularComponent
#check LinearGrading.regularComponent
#check unit_image_invertible
#check strong_iff_regular
#check ModuleEquivalence.regularTwist
#check ModuleEquivalence.regularTwistIso
#check ModuleEquivalence.regularTwist_isEquivalence
#check PicardMultiplication.IsCrossed
#check InvertibleBimoduleClass.Extension.exists_crossed_iff

-- Section 4. Multiplication in homogeneous coordinates.
#check LinearGrading.IsStrong.frame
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
#check FusionGrading.GradedEquivalence.strong_iff
#check crossedClassification
#check crossedClassification_apply
#check crossedClassification_symm_apply

-- Definition 5.3 and Theorem 5.4. Central exchange and the mixed hexagons.
#check RelativeHalfBraiding.tensor_change
#check RelativeHalfBraiding.exchange
#check RelativeCenter.exchangeInvertible
#check RelativeCenter.invertible
#check RelativeCenter.supported
#check RelativeCenter.supportedIso
#check Frame.relativeLine
#check Frame.centralFactor
#check Frame.forget_relativeFactorIso
#check Frame.centralExchange
#check Frame.centralExchange_spec
#check Frame.CenterTables
#check Frame.centerClassification
#check RelativeCenter.comparison_iso
#check RelativeCenter.comparison_tensor
#check Frame.factor_crossing
#check Frame.CenterTables.Mixed
#check Frame.CenterTables.Coherent.mixed

-- Central modification and equations (5.5) and (5.6).
#check FactorTrees.left_swap
#check FactorTrees.right_swap
#check FactorTrees.left_block
#check FactorTrees.right_block
#check FactorTrees.descend
#check Frame.centralOmega
#check Frame.centralOmega_spec
#check Frame.pairAt_exchange
#check Frame.leftTree_block
#check Frame.rightTree_block
#check Frame.CenterTables.LeftHexagon
#check Frame.CenterTables.RightHexagon
#check Frame.CenterTables.Coherent.hexagons

-- Half-braidings from the two types of generators.
#check CrossingSquare.tensor
#check CrossingSquare.pairMap_hom
#check Frame.GeneratorCrossing.pair_natural
#check Frame.GeneratorCrossing.tensor
#check Frame.GeneratorCrossing.first
#check Frame.GeneratorCrossing.second
#check Frame.GeneratorCrossing.extend

-- Sufficiency of (5.3)–(5.6) and Theorem 5.4.
#check TensorFactors.valid_of_halfBraidings
#check CrossingSquare.interchange
#check CrossingSquare.rotate
#check RelativeHalfBraiding.twist
#check RelativeHalfBraiding.intertwine_change
#check Frame.twisted_product
#check Frame.neutralGenerator
#check Frame.CenterTables.liftPair
#check Frame.CenterTables.pair_encoded
#check Frame.line_swap
#check FactorTrees.left_block_iff
#check FactorTrees.right_block_iff
#check FactorTrees.ascend
#check Frame.CenterTables.left_product
#check Frame.CenterTables.right_product
#check Frame.CenterTables.upperGenerator
#check Frame.CenterTables.lowerGenerator
#check Frame.CenterTables.Reduced
#check Frame.CenterTables.coherent_iff
#check Frame.reducedClassification

-- Recovering the modification square and (3.1) by cancellation.
#check FactorTrees.insert_nest
#check FactorTrees.insert_slide
#check FactorTrees.lift_append
#check FactorTrees.lift_insert
#check FactorTrees.pentagon_cancel
#check Frame.psi_spec
#check Frame.chi_spec
#check Frame.omega_spec
#check Frame.Tail.compare_spec
#check Frame.Tail.pentagon
#check Frame.omega_modification
#check Frame.outer_pentagon

-- All reduced outer-action equations for a choice of homogeneous lines.
#check FactorTransport.Intertwines.determined
#check FactorTransport.Intertwines.through_iff
#check FactorTransport.Intertwines.stack_across
#check Frame.outerCore
#check Frame.chi_natural
#check Frame.chi_tensor
#check Frame.chi_unit
#check CrossedSystem
#check CrossedSystem.Coherent
#check Frame.system
#check Frame.system_coherent

-- Deriving the full pentagon on pairs from the reduced equations.
#check FactorSquare.comp
#check FactorSquare.compare
#check FactorSquare.cancel_split
#check FactorTranslation.map_square
#check FactorSquare.split_extend
#check CrossedSystem.compose
#check CrossedSystem.Compatible.compose_linear
#check CrossedSystem.Coherent.translation_pentagon
#check CrossedSystem.reassociate
#check CrossedSystem.Coherent.pentagon_pairs

-- Naturality on all pairs.
#check CrossedSystem.Compatible.move_natural
#check CrossedSystem.Compatible.reassociate_natural

-- Section 3.3 with unnormalized data, finite sums and the neutral equivalence
#check CrossedSystem.LinearData.pentagon
#check CrossedSystem.LinearData.unit_invertible
#check CrossedSystem.LinearData.monoidal
#check CrossedSystem.LinearData.δ_assoc
#check CrossedSystem.LinearData.split_unit
#check CrossedSystem.LinearData.homogeneous
#check CrossedSystem.LinearData.strong
#check CrossedSystem.LinearData.baseEquivalence

-- Recovery of the original grading by the reduced crossed product
#check Frame.reduced
#check Frame.reassociate_eval
#check Frame.comparison_natural
#check Frame.comparison_assoc
#check Frame.assembled
#check Frame.recover
#check Frame.recoverIso

-- Theorem 4.1, inducing a graded functor from the generator comparisons
#check FactorImage.lift_insert
#check FactorImage.lift_append
#check CrossedSystem.Image
#check CrossedSystem.Image.reassociate_eval
#check CrossedSystem.Image.comparison_assoc
#check CrossedSystem.LinearData.Mapping
#check CrossedSystem.LinearData.Mapping.induce
#check CrossedSystem.LinearData.Mapping.restriction
#check CrossedSystem.LinearData.Mapping.formula_natural

-- Theorem 4.1, transformations on generators and full faithfulness of induction
#check FactorTransport.Intertwines.tensor_unit
#check CrossedSystem.Image.OnPairs.formula
#check CrossedSystem.Image.OnPairs.product
#check CrossedSystem.Image.OnPairs.cross
#check CrossedSystem.Image.cellEquiv
#check CrossedSystem.LinearData.Mapping.cellEquiv
#check CrossedSystem.LinearData.Mapping.realizeFF
#check CrossedSystem.LinearData.Mapping.inductionFF

-- Theorem 4.1, local equivalence in generator coordinates for a framed source
#check CrossedSystem.Image.push
#check CrossedSystem.Image.push_eval
#check Frame.native
#check Frame.generatorMap
#check Frame.generatorCell
#check Frame.generatorEquivalence

-- Biequivalence with maps on the completed products
#check CrossedCategory.ofGraded
#check OuterSystem.counit
#check OuterSystem.onPairs
#check OuterSystem.fromExtracted
#check OuterSystem.biequivalence

-- Realizing generators by right module endofunctors.
#check RightTranslation.eval
#check RightTranslation.present
#check CrossedSystem.LinearData.pre_pentagon
#check CrossedSystem.LinearData.act_pentagon
#check CrossedSystem.LinearData.neutralOp
#check CrossedSystem.LinearData.lineOp
#check CrossedSystem.LinearData.neutralAction
#check CrossedSystem.LinearData.preTensor

-- Comparisons of the regular generator image.
#check CrossedSystem.LinearData.crossOp
#check CrossedSystem.LinearData.productOp
#check CrossedSystem.LinearData.tag_invertible
#check CrossedSystem.LinearData.line_invertible
#check CrossedSystem.LinearData.action_natural
#check CrossedSystem.LinearData.action_tensor
#check CrossedSystem.LinearData.action_double
#check CrossedSystem.LinearData.action_triple
#check CrossedSystem.LinearData.regularImage

-- Local equivalence for arbitrary input systems.
#check CrossedSystem.LinearData.regular_move
#check CrossedSystem.LinearData.regular_structure
#check CrossedSystem.LinearData.regular_assoc
#check CrossedSystem.LinearData.regular_tensor
#check CrossedSystem.LinearData.generatorImage
#check CrossedSystem.LinearData.generatorIso
#check CrossedSystem.LinearData.generator_tensor
#check CrossedSystem.LinearData.Mapping.restrictGenerators
#check CrossedSystem.LinearData.Mapping.generatorCell
#check CrossedSystem.LinearData.Mapping.realizeEquivalence
#check CrossedSystem.LinearData.Mapping.inductionEquivalence
#check CrossedSystem.LinearData.Mapping.generatorEquivalence
#check CrossedSystem.LinearData.Mapping.outerGenerators

-- Section 3.3 over any field and grading group.
#check OrthogonalSum.comparison
#check OrthogonalSum.abelian
#check OrthogonalSum.decompose
#check OrthogonalSum.exact_pairs
#check CrossedSystem.LinearData.decomposition
#check CrossedSystem.LinearData.grading
#check CrossedSystem.LinearData.graded
#check CrossedSystem.LinearData.represent
#check CrossedSystem.LinearData.crossed
#check CrossedSystem.LinearData.leftFormula
#check CrossedSystem.LinearData.rightFormula
#check CrossedSystem.LinearData.exact_left
#check CrossedSystem.LinearData.exact_right

-- The neutral tensor equivalence and scalar endomorphisms.
#check CrossedSystem.LinearData.mark
#check CrossedSystem.LinearData.base
#check CrossedSystem.LinearData.scalars

-- Inversion without rigidity of the test category and the general grading.
#check RelativeCenter.mate_iso
#check RelativeCenter.inverse
#check RelativeCenter.inversePairing
#check RelativeCenter.invertible_of_pairing
#check LinearGrading.homogeneousGenerators
#check LinearGrading.GradedEquivalence.component_iff
#check LinearGrading.neutral_axioms
#check LinearGrading.Frame.linePairing
#check LinearGrading.Frame.relativeEval

-- Compatibility with gradings of fusion categories.
#check FusionGrading.linearGrading
#check FusionGrading.linearGrading_iff
#check FusionGrading.crossed_iff_linear
#check FusionGrading.IsStrong.frame

-- Proposition 3.6 for arbitrary fields and groups.
#check CrossedSystem.defect_exists
#check CrossedSystem.pentagon_iff
#check CrossedSystem.Defect.pairs
#check CrossedSystem.PreData.weight
#check CrossedSystem.PreData.line_defect
#check CrossedSystem.PreData.cocycle
#check CrossedSystem.scale_compatible
#check CrossedSystem.Defect.scale
#check CrossedSystem.PreData.defect
#check CrossedSystem.PreData.unique
#check CrossedSystem.PreData.coherent_iff
#check CrossedSystem.PreData.change_defect
#check CrossedSystem.PreData.corrects_iff
#check CrossedSystem.PreData.obstruction
#check CrossedSystem.PreData.invariant
#check CrossedSystem.PreData.obstruction_zero
#check CrossedSystem.PreData.exists_coherent
