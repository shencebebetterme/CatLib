/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 05:47:38 +08:00
-/
module

import CatLib.FusionCategory.Grading.CrossedClassification
import CatLib.FusionCategory.Grading.RegularComponent
import CatLib.FusionCategory.Grading.CentralBraiding
import CatLib.FusionCategory.Grading.CrossedComparisons
import CatLib.FusionCategory.Grading.CrossedMaps
import CatLib.FusionCategory.Grading.CentralMixedHexagon
import CatLib.FusionCategory.Grading.CentralLineHexagons
import CatLib.FusionCategory.Grading.GeneratorHalfBraiding
import CatLib.FusionCategory.Grading.CentralBraidingCriterion
import CatLib.FusionCategory.Grading.OuterPentagon
import CatLib.FusionCategory.Grading.CoherentOuterAction
import CatLib.CategoryTheory.Monoidal.CrossedSystemReassociation
import CatLib.CategoryTheory.Monoidal.CrossedSystemNaturality
import CatLib.FusionCategory.Grading.CrossedSystemRealization
import CatLib.FusionCategory.Grading.CrossedAssembly
import CatLib.FusionCategory.Grading.CrossedSystemMaps
import CatLib.FusionCategory.Grading.CrossedSystemMapCells
import CatLib.FusionCategory.Grading.CrossedSystemFrame
import CatLib.FusionCategory.Grading.CrossedBiequivalence
import CatLib.CategoryTheory.Monoidal.CrossedSystemNeutralAction
import CatLib.CategoryTheory.Monoidal.CrossedSystemActionLaws
import CatLib.FusionCategory.Grading.CrossedSystemGenerators
import CatLib.TensorCategory.Grading.Crossed.Exact
import CatLib.TensorCategory.Grading.Crossed.Neutral
import CatLib.TensorCategory.Center.RelativeInverse
import CatLib.TensorCategory.Grading.Crossed.Fusion
import CatLib.TensorCategory.Grading.Crossed.Obstruction.Class

/-! # Crossed product tensor categories

César Galindo, [arXiv:0911.0881](https://arxiv.org/abs/0911.0881).
-/

open CatLib CatLib.FusionGrading CatLib.LinearGrading

-- Section 3. Regular components, translation and the obstruction.
#print axioms FusionGrading.regularComponent
#print axioms LinearGrading.regularComponent
#print axioms unit_image_invertible
#print axioms strong_iff_regular
#print axioms ModuleEquivalence.regularTwist
#print axioms ModuleEquivalence.regularTwistIso
#print axioms ModuleEquivalence.regularTwist_isEquivalence
#print axioms PicardMultiplication.IsCrossed
#print axioms InvertibleBimoduleClass.Extension.exists_crossed_iff

-- Section 4. Multiplication in homogeneous coordinates.
#print axioms LinearGrading.IsStrong.frame
#print axioms Frame.chart
#print axioms Frame.twist
#print axioms Frame.move
#print axioms Frame.move_natural
#print axioms Frame.factor
#print axioms Frame.factor_invertible
#print axioms Frame.factorIso
#print axioms Frame.tensorIso
#print axioms Frame.tensorIso_natural

#print axioms Frame.chi
#print axioms Frame.omega
#print axioms Frame.coordinate_product
#print axioms Frame.coordinate_tensorHom
#print axioms Frame.reconstruction
#print axioms TensorGenerators.restrictExtend
#print axioms TensorGenerators.extend_monoidal_iso
#print axioms Presentation.gradedMapEquivalence
#print axioms Frame.mapEquivalence
#print axioms Frame.shift_invertible
#print axioms Frame.shiftProduct
#print axioms Frame.imageIso
#print axioms Frame.imageIso_natural
#print axioms Frame.cell_formula
#print axioms Frame.cell_ext

-- Section 5. Braiding over the specified neutral crossing.
#print axioms TensorGenerators.braidingEquiv
#print axioms homogeneousBraiding
#print axioms homogeneousBraiding_apply
#print axioms ExtendsNeutral
#print axioms Frame.commutative
#print axioms Frame.Central
#print axioms Frame.central
#print axioms RelativeHalfBraiding.difference
#print axioms RelativeHalfBraiding.difference_spec
#print axioms TensorFactors.Triple.crossing
#print axioms TensorFactors.Triple.Valid
#print axioms TensorFactors.classification
#print axioms Frame.braidingClassification
#print axioms Frame.theta
#print axioms Frame.theta_spec
#print axioms Frame.exchangeIso
#print axioms Frame.Tables
#print axioms Frame.encode
#print axioms Frame.decode_spec
#print axioms Frame.centralClassification

-- Section 6. Recognition and classification using bimodule products.
#print axioms InvertibleBimoduleClass.Extension.crossed_iff
#print axioms FusionGrading.GradedEquivalence.strong_iff
#print axioms crossedClassification
#print axioms crossedClassification_apply
#print axioms crossedClassification_symm_apply

-- Definition 5.3 and Theorem 5.4. Central exchange and the mixed hexagons.
#print axioms RelativeHalfBraiding.tensor_change
#print axioms RelativeHalfBraiding.exchange
#print axioms RelativeCenter.exchangeInvertible
#print axioms RelativeCenter.invertible
#print axioms RelativeCenter.supported
#print axioms RelativeCenter.supportedIso
#print axioms Frame.relativeLine
#print axioms Frame.centralFactor
#print axioms Frame.forget_relativeFactorIso
#print axioms Frame.centralExchange
#print axioms Frame.centralExchange_spec
#print axioms Frame.CenterTables
#print axioms Frame.centerClassification
#print axioms RelativeCenter.comparison_iso
#print axioms RelativeCenter.comparison_tensor
#print axioms Frame.factor_crossing
#print axioms Frame.CenterTables.Mixed
#print axioms Frame.CenterTables.Coherent.mixed

-- Central modification and equations (5.5) and (5.6).
#print axioms FactorTrees.left_swap
#print axioms FactorTrees.right_swap
#print axioms FactorTrees.left_block
#print axioms FactorTrees.right_block
#print axioms FactorTrees.descend
#print axioms Frame.centralOmega
#print axioms Frame.centralOmega_spec
#print axioms Frame.pairAt_exchange
#print axioms Frame.leftTree_block
#print axioms Frame.rightTree_block
#print axioms Frame.CenterTables.LeftHexagon
#print axioms Frame.CenterTables.RightHexagon
#print axioms Frame.CenterTables.Coherent.hexagons

-- Half-braidings from the two types of generators.
#print axioms CrossingSquare.tensor
#print axioms CrossingSquare.pairMap_hom
#print axioms Frame.GeneratorCrossing.pair_natural
#print axioms Frame.GeneratorCrossing.tensor
#print axioms Frame.GeneratorCrossing.first
#print axioms Frame.GeneratorCrossing.second
#print axioms Frame.GeneratorCrossing.extend

-- Sufficiency of (5.3)–(5.6) and Theorem 5.4.
#print axioms TensorFactors.valid_of_halfBraidings
#print axioms CrossingSquare.interchange
#print axioms CrossingSquare.rotate
#print axioms RelativeHalfBraiding.twist
#print axioms RelativeHalfBraiding.intertwine_change
#print axioms Frame.twisted_product
#print axioms Frame.neutralGenerator
#print axioms Frame.CenterTables.liftPair
#print axioms Frame.CenterTables.pair_encoded
#print axioms Frame.line_swap
#print axioms FactorTrees.left_block_iff
#print axioms FactorTrees.right_block_iff
#print axioms FactorTrees.ascend
#print axioms Frame.CenterTables.left_product
#print axioms Frame.CenterTables.right_product
#print axioms Frame.CenterTables.upperGenerator
#print axioms Frame.CenterTables.lowerGenerator
#print axioms Frame.CenterTables.Reduced
#print axioms Frame.CenterTables.coherent_iff
#print axioms Frame.reducedClassification

-- Recovering the modification square and (3.1) by cancellation.
#print axioms FactorTrees.insert_nest
#print axioms FactorTrees.insert_slide
#print axioms FactorTrees.lift_append
#print axioms FactorTrees.lift_insert
#print axioms FactorTrees.pentagon_cancel
#print axioms Frame.psi_spec
#print axioms Frame.chi_spec
#print axioms Frame.omega_spec
#print axioms Frame.Tail.compare_spec
#print axioms Frame.Tail.pentagon
#print axioms Frame.omega_modification
#print axioms Frame.outer_pentagon

-- All reduced outer-action equations for a choice of homogeneous lines.
#print axioms FactorTransport.Intertwines.determined
#print axioms FactorTransport.Intertwines.through_iff
#print axioms FactorTransport.Intertwines.stack_across
#print axioms Frame.outerCore
#print axioms Frame.chi_natural
#print axioms Frame.chi_tensor
#print axioms Frame.chi_unit
#print axioms CrossedSystem
#print axioms CrossedSystem.Coherent
#print axioms Frame.system
#print axioms Frame.system_coherent

-- Deriving the full pentagon on pairs from the reduced equations.
#print axioms FactorSquare.comp
#print axioms FactorSquare.compare
#print axioms FactorSquare.cancel_split
#print axioms FactorTranslation.map_square
#print axioms FactorSquare.split_extend
#print axioms CrossedSystem.compose
#print axioms CrossedSystem.Compatible.compose_linear
#print axioms CrossedSystem.Coherent.translation_pentagon
#print axioms CrossedSystem.reassociate
#print axioms CrossedSystem.Coherent.pentagon_pairs

-- Naturality on all pairs.
#print axioms CrossedSystem.Compatible.move_natural
#print axioms CrossedSystem.Compatible.reassociate_natural

-- Section 3.3 with unnormalized data, finite sums and the neutral equivalence
#print axioms CrossedSystem.LinearData.pentagon
#print axioms CrossedSystem.LinearData.unit_invertible
#print axioms CrossedSystem.LinearData.monoidal
#print axioms CrossedSystem.LinearData.δ_assoc
#print axioms CrossedSystem.LinearData.split_unit
#print axioms CrossedSystem.LinearData.homogeneous
#print axioms CrossedSystem.LinearData.strong
#print axioms CrossedSystem.LinearData.baseEquivalence

-- Recovery of the original grading by the reduced crossed product
#print axioms Frame.reduced
#print axioms Frame.reassociate_eval
#print axioms Frame.comparison_natural
#print axioms Frame.comparison_assoc
#print axioms Frame.assembled
#print axioms Frame.recover
#print axioms Frame.recoverIso

-- Theorem 4.1, inducing a graded functor from the generator comparisons
#print axioms FactorImage.lift_insert
#print axioms FactorImage.lift_append
#print axioms CrossedSystem.Image
#print axioms CrossedSystem.Image.reassociate_eval
#print axioms CrossedSystem.Image.comparison_assoc
#print axioms CrossedSystem.LinearData.Mapping
#print axioms CrossedSystem.LinearData.Mapping.induce
#print axioms CrossedSystem.LinearData.Mapping.restriction
#print axioms CrossedSystem.LinearData.Mapping.formula_natural

-- Theorem 4.1, transformations on generators and full faithfulness of induction
#print axioms FactorTransport.Intertwines.tensor_unit
#print axioms CrossedSystem.Image.OnPairs.formula
#print axioms CrossedSystem.Image.OnPairs.product
#print axioms CrossedSystem.Image.OnPairs.cross
#print axioms CrossedSystem.Image.cellEquiv
#print axioms CrossedSystem.LinearData.Mapping.cellEquiv
#print axioms CrossedSystem.LinearData.Mapping.realizeFF
#print axioms CrossedSystem.LinearData.Mapping.inductionFF

-- Theorem 4.1, local equivalence in generator coordinates for a framed source
#print axioms CrossedSystem.Image.push
#print axioms CrossedSystem.Image.push_eval
#print axioms Frame.native
#print axioms Frame.generatorMap
#print axioms Frame.generatorCell
#print axioms Frame.generatorEquivalence

-- Biequivalence with maps on the completed products
#print axioms CrossedCategory.ofGraded
#print axioms OuterSystem.counit
#print axioms OuterSystem.onPairs
#print axioms OuterSystem.fromExtracted
#print axioms OuterSystem.biequivalence

-- Realizing generators by right module endofunctors.
#print axioms RightTranslation.eval
#print axioms RightTranslation.present
#print axioms CrossedSystem.LinearData.pre_pentagon
#print axioms CrossedSystem.LinearData.act_pentagon
#print axioms CrossedSystem.LinearData.neutralOp
#print axioms CrossedSystem.LinearData.lineOp
#print axioms CrossedSystem.LinearData.neutralAction
#print axioms CrossedSystem.LinearData.preTensor

-- Comparisons of the regular generator image.
#print axioms CrossedSystem.LinearData.crossOp
#print axioms CrossedSystem.LinearData.productOp
#print axioms CrossedSystem.LinearData.tag_invertible
#print axioms CrossedSystem.LinearData.line_invertible
#print axioms CrossedSystem.LinearData.action_natural
#print axioms CrossedSystem.LinearData.action_tensor
#print axioms CrossedSystem.LinearData.action_double
#print axioms CrossedSystem.LinearData.action_triple
#print axioms CrossedSystem.LinearData.regularImage

-- Local equivalence for arbitrary input systems.
#print axioms CrossedSystem.LinearData.regular_move
#print axioms CrossedSystem.LinearData.regular_structure
#print axioms CrossedSystem.LinearData.regular_assoc
#print axioms CrossedSystem.LinearData.regular_tensor
#print axioms CrossedSystem.LinearData.generatorImage
#print axioms CrossedSystem.LinearData.generatorIso
#print axioms CrossedSystem.LinearData.generator_tensor
#print axioms CrossedSystem.LinearData.Mapping.restrictGenerators
#print axioms CrossedSystem.LinearData.Mapping.generatorCell
#print axioms CrossedSystem.LinearData.Mapping.realizeEquivalence
#print axioms CrossedSystem.LinearData.Mapping.inductionEquivalence
#print axioms CrossedSystem.LinearData.Mapping.generatorEquivalence
#print axioms CrossedSystem.LinearData.Mapping.outerGenerators

-- Section 3.3 over any field and grading group.
#print axioms OrthogonalSum.comparison
#print axioms OrthogonalSum.abelian
#print axioms OrthogonalSum.decompose
#print axioms OrthogonalSum.exact_pairs
#print axioms CrossedSystem.LinearData.decomposition
#print axioms CrossedSystem.LinearData.grading
#print axioms CrossedSystem.LinearData.graded
#print axioms CrossedSystem.LinearData.represent
#print axioms CrossedSystem.LinearData.crossed
#print axioms CrossedSystem.LinearData.leftFormula
#print axioms CrossedSystem.LinearData.rightFormula
#print axioms CrossedSystem.LinearData.exact_left
#print axioms CrossedSystem.LinearData.exact_right

-- The neutral tensor equivalence and scalar endomorphisms.
#print axioms CrossedSystem.LinearData.mark
#print axioms CrossedSystem.LinearData.base
#print axioms CrossedSystem.LinearData.scalars

-- Inversion without rigidity of the test category and the general grading.
#print axioms RelativeCenter.mate_iso
#print axioms RelativeCenter.inverse
#print axioms RelativeCenter.inversePairing
#print axioms RelativeCenter.invertible_of_pairing
#print axioms LinearGrading.homogeneousGenerators
#print axioms LinearGrading.GradedEquivalence.component_iff
#print axioms LinearGrading.neutral_axioms
#print axioms LinearGrading.Frame.linePairing
#print axioms LinearGrading.Frame.relativeEval

-- Compatibility with gradings of fusion categories.
#print axioms FusionGrading.linearGrading
#print axioms FusionGrading.linearGrading_iff
#print axioms FusionGrading.crossed_iff_linear
#print axioms FusionGrading.IsStrong.frame

-- Proposition 3.6 for arbitrary fields and groups.
#print axioms CrossedSystem.defect_exists
#print axioms CrossedSystem.pentagon_iff
#print axioms CrossedSystem.Defect.pairs
#print axioms CrossedSystem.PreData.weight
#print axioms CrossedSystem.PreData.line_defect
#print axioms CrossedSystem.PreData.cocycle
#print axioms CrossedSystem.scale_compatible
#print axioms CrossedSystem.Defect.scale
#print axioms CrossedSystem.PreData.defect
#print axioms CrossedSystem.PreData.unique
#print axioms CrossedSystem.PreData.coherent_iff
#print axioms CrossedSystem.PreData.change_defect
#print axioms CrossedSystem.PreData.corrects_iff
#print axioms CrossedSystem.PreData.obstruction
#print axioms CrossedSystem.PreData.invariant
#print axioms CrossedSystem.PreData.obstruction_zero
#print axioms CrossedSystem.PreData.exists_coherent
