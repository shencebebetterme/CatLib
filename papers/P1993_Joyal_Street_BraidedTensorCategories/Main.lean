/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.BraidedStrictification
public import CatLib.CategoryTheory.Monoidal.SkeletalBraidedFunctor
public import CatLib.FusionCategory.Pointed.PreMetricClassification
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-! # Braided tensor categories

André Joyal and Ross Street (1993). [Source](https://doi.org/10.1016/aima.1993.1055)

Strictify braided categories and classify pointed braided fusion categories via pre-metric groups.

[Paper 41 · scope and proofs](../../docs/papers/Foundations.md#p41)
-/

open CategoryTheory CatLib

-- Unit compatibility and strictification, followed by the scalar skeletal case.
#check CategoryTheory.braiding_leftUnitor
#check Strictification.evaluation_braiding
#check Strictification.strictMonoidalEquivalence_braided
#check Strictification.strictMonoidalEquivalence_inverse_braided
#check AbelianThreeCocycle.braidedFunctor_iff
#check PointedBraidedFusion.classification
#check PointedBraidedFusion.classificationOnModels
