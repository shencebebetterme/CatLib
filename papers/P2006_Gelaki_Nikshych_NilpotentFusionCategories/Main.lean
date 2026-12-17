/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.FusionCategory.FusionCategoryIntegrality
public import CatLib.FusionCategory.FusionGradings
public import CatLib.FusionCategory.Grading.CentralSeries
public import CatLib.FusionCategory.Grading.NilpotentTower
public import CatLib.FusionRing.Grading.UniversalGrading

/-! # Nilpotent fusion categories

Shlomo Gelaki and Dmitri Nikshych (2006). [Source](https://arxiv.org/abs/math/0610726v2)

Construct the universal and square-class gradings and deduce integrality for odd global FP dimension.

[Paper 28 · scope and proofs](../../docs/papers/Fusion.md#p28)
-/

open CatLib

-- Theorem 3.5 and Corollary 3.7. The neutral component is the full
-- adjoint category. Every faithful grading is a quotient of this one.
#check fusionUniversalGrading_faithful
#check fusionUniversalGrading_neutral
#check fusionUniversalGrading_lift
#check PositiveBasis.Grading.lift_surjective
-- Theorem 3.10 and Corollary 3.11 use the grading by rational square classes.
#check IsWeaklyIntegralFusion.exists_squareClassGrading
#check isIntegralFusion_of_odd_globalFPDim
#check ClosedSimpleClasses.property_eq_units_of_trivial_grading
