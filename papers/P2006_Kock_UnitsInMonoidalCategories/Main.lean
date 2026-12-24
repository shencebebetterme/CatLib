/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.UnitComparison
public import CatLib.CategoryTheory.Monoidal.UnitUniqueness
public import CatLib.CategoryTheory.Monoidal.UnitTwoFunctor
public import CatLib.CategoryTheory.Monoidal.SaavedraMonoid
public import CatLib.CategoryTheory.Monoidal.UnitExamples
public import CatLib.CategoryTheory.Monoidal.OneSidedUnit

/-! # Elementary remarks on units in monoidal categories

Joachim Kock (2006). [Source](https://arxiv.org/abs/math/0507349)

Compare unit structures before choosing a unit. Prove the isomorphisms of categories
of units, of strict 2-categories of strong monoidal functors and of categories of
monoid objects. Characterize lax compatibility and separate the two unit laws.

[Paper 40 · scope and proofs](../../docs/papers/Foundations.md#p40)
-/

open CategoryTheory CatLib

#check existsUnique_unit_comparison
#check existsUnique_unitIso
#check existsUnique_tensorator_unit

open TensorReassociation

-- Kock §§1–2. Units and arrows before any unit has been chosen.
#check LR.monoidal
#check LR.self
#check LR.left_tensor
#check LR.right_tensor
#check triangle_of_unitors
#check Saavedra.ofUnitors
#check Saavedra.toLR
#check LR.toSaavedra_toLR
#check Saavedra.toLR_toSaavedra
#check unitEquiv
#check LR.ext_left
#check LR.ext_right
#check tensorCancellable_iff_isIso
#check LR.left_iff_right
#check LR.compatible_iff_saavedra
#check LR.existsUnique_compatible
#check LRUnit.uniqueHom
#check SaavedraUnit.uniqueHom
#check unitCategoryIso
#check lrToSaavedra_forget
#check saavedraToLR_forget
#check LR.tensor_left
#check LR.tensor_right
#check Saavedra.tensor_mul
#check LRUnit.forgetComparison
#check AdditiveExample.bimorphism_not_cancellable

-- Kock §3. Strong functors, lifts, and the isomorphism of strict 2-categories.
#check Comparison.lrMap_iff_saavedraMap
#check Comparison.saavedraMap_iff_compatible
#check Comparison.unique_of_image
#check Comparison.exists_lrMap_iff
#check Comparison.change_units
#check Comparison.lrMap_iff_left
#check Comparison.lrMap_iff_right
#check Comparison.unit_of_multiplicative
#check Comparison.Lift.imageMul_eq
#check Comparison.Lift.forget
#check Comparison.Lift.comparison_hom
#check Comparison.lift
#check Comparison.nonempty_lift_iff
#check UnitPresentation.units
#check UnitPresentation.categoryIso
#check UnitPresentation.bicategory
#check UnitPresentation.changeTwoFunctor
#check UnitPresentation.changeTwoFunctor_comp

-- Kock §§4–5. Monoids and contractible categories of units.
#check SaavedraMonoid.categoryIso
#check gentle_iff
#check LRUnit.gentle
#check pointEquiv
#check Saavedra.compatible_iff_point
#check Comparison.fairUnit
#check Comparison.fairComparison_forget
#check Comparison.fairEquivalence
#check Comparison.fair_square
#check FairExample.equivalent_not_isomorphic

-- Kock §6. Lax functors and independence of the two unit laws.
#check GentleUnit.unit_laws
#check GentleUnit.left_of_epi
#check GentleUnit.right_of_epi
#check LaxTensorator.lr_iff_saavedra
#check LaxTensorator.lr_of_mono
#check LaxTensorator.saavedra_of_unit_isos
#check saavedraLaxEquiv
#check OneSidedTensor.whisker_not_mono
#check OneSidedTensor.one_sided
