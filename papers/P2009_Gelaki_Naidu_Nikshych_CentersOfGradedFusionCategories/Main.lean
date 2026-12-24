/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.FusionCategory.Grading.LeftTranslationBimodule
public import CatLib.FusionCategory.Grading.RightTranslationBimodule
public import CatLib.FusionCategory.Grading.RelativeNeutralEquivalence
public import CatLib.FusionCategory.Grading.RelativeEquivalence
public import CatLib.FusionCategory.Grading.RelativeRepresentation
public import CatLib.FusionCategory.Grading.NeutralDescentDimension
public import CatLib.FusionCategory.Grading.NeutralDescentEquivalence

/-! # Centers of graded fusion categories

Shlomo Gelaki, Deepak Naidu and Dmitri Nikshych (2009). [Source](https://arxiv.org/abs/0905.3117v1)

Construct the crossed braiding on the relative center, recover the ordinary center by equivariantization and the neutral center by de-equivariantization.

[Paper 23 · scope and proofs](../../docs/papers/Morita.md#p23)
-/

open CatLib

-- Proposition 3.1. The module and bimodule equivalences (19)–(21).
#check FusionGrading.cancel_component
#check FusionGrading.existsUnique_component_map_on
#check FusionGrading.componentTranslations
#check FusionGrading.componentTranslationsFullyFaithful
#check FusionGrading.translation_summand
#check FusionGrading.translationEquivalence
#check FusionGrading.RelativePiece
#check FusionGrading.leftTranslations
#check FusionGrading.leftTranslationsFullyFaithful
#check FusionGrading.actionCoefficient
#check FusionGrading.representingPiece
#check FusionGrading.representingPieceIso
#check FusionGrading.leftTranslationEquivalence
#check FusionGrading.rightTranslations
#check FusionGrading.rightTranslationEquivalence
#check BimoduleFunctor.prePost
#check BimoduleFunctor.postPre
#check FusionGrading.centralLeftTranslation
#check FusionGrading.centralRightTranslation
#check FusionGrading.leftTranslationBimoduleEquivalence
#check FusionGrading.rightTranslationBimoduleEquivalence

-- The grading (18) and translation (22)–(24).
#check RelativeCenter.centralLift
#check RelativeCenter.fusion
#check RelativeCenter.exists_restrict_retract
#check FusionGrading.relativeGrading
#check FusionGrading.relativeGrading_component
#check FusionGrading.relativeGrading_faithful
#check FusionGrading.translatedCoefficient
#check FusionGrading.translatedCoefficient_comm
#check FusionGrading.translatedCoefficient_mul
#check FusionGrading.relativeAction
#check FusionGrading.relativeTranslation
#check FusionGrading.RelativeTranslation.tensorAction
#check FusionGrading.RelativeTranslation.translate_relative
#check FusionGrading.RelativeTranslation.pieceAction
#check FusionGrading.RelativeTranslation.pieceComparisonIso

-- Lemma 3.2 and Theorem 3.3.
#check FusionGrading.RelativeTranslation.cross
#check FusionGrading.RelativeTranslation.cross_left
#check FusionGrading.RelativeTranslation.cross_right
#check FusionGrading.RelativeTranslation.equivariance
#check FusionGrading.RelativeTranslation.forward
#check FusionGrading.RelativeTranslation.reverse
#check FusionGrading.RelativeTranslation.unit_left
#check FusionGrading.RelativeTranslation.unit_right
#check FusionGrading.relativeCenterCrossing

-- Remark 3.4. The restriction to the ordinary center of the neutral component.
#check RelativeCenter.ofSubcategoryFullyFaithful
#check RelativeCenter.Stable.tensorAction
#check FusionGrading.gradedCenterAction
#check FusionGrading.gradedCenterTensorAction
#check FusionGrading.gradedCenterAction_braided

-- Theorem 3.5. The reverse braiding gives the half-braiding convention of (1).
#check FusionGrading.RelativeTranslation.comparison
#check FusionGrading.RelativeTranslation.fullyFaithful
#check FusionGrading.RelativeTranslation.comparisonMonoidal
#check FusionGrading.RelativeTranslation.extension_homogeneous
#check FusionGrading.RelativeTranslation.extension_neutral
#check FusionGrading.RelativeTranslation.centralObject
#check FusionGrading.RelativeTranslation.comparisonIso
#check FusionGrading.RelativeTranslation.gauged_exchange
#check FusionGrading.RelativeTranslation.braidedComparison
#check FusionGrading.relativeCenterEquivalence

-- Equation (27) and Remark 3.6.
#check FusionGrading.relativeColumn
#check FusionGrading.relativeCopower
#check FusionGrading.translate_column
#check FusionGrading.RelativeTranslation.representationComparison
#check FusionGrading.representation_essImage_iff

-- Corollary 3.7. For a faithful grading, de-equivariantize the centralizer
-- of `Rep(G)` in `Z(C)` to recover the center of the neutral component.
#check FusionGrading.neutralCarriers_essImage_iff_centralizes
#check FusionGrading.neutralCenterEquivalence

-- Remark 3.8. The neutral component with its induced braiding.
#check FusionGrading.relativeSupport_eq
#check FusionGrading.relativeNeutral
#check FusionGrading.relativeNeutralEquivalence
