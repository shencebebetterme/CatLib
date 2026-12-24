/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.BraidedStrictification
public import CatLib.CategoryTheory.Monoidal.Braid.Permutation
public import CatLib.CategoryTheory.Monoidal.SkeletalBraidedFunctor
public import CatLib.FusionCategory.Pointed.PreMetricClassification
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-! # Braided tensor categories

André Joyal and Ross Street (1993). [Source](https://doi.org/10.1016/aima.1993.1055)

Characterize universal diagram equality by Artin braid equality.
Construct the free braided monoidal category on one object and on a set
of colours, with the equivalences on functors and transformations.
The reader also includes braided strictification and the pointed fusion case.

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

open StringDiagram

-- The strict braid category on the presented Artin groups.
#check ArtinBraid.insert_commute
#check ArtinBraid.juxtapose_mul
#check ArtinBraid.block_add_left
#check ArtinBraid.block_add_right
#check ArtinBraid.block_natural
#check Braid.autEquiv
#check Braid.strict
#check Braid.braided
#check Braid.crossing
#check Braid.hom_induction

-- The universal property on one free object.
#check Braid.concat_action_left
#check Braid.concat_action_right
#check Braid.evaluate_generator
#check preservesCrossing_of_generators
#check Braid.braided_iff
#check Braid.evaluateBraided
#check Braid.existsUnique_transformation
#check Braid.fullyFaithful
#check Braid.universal
#check Braid.universal_inverse

-- Universal coherence with arbitrary assignments, including repeated labels.
#check Limits.FormalCoproduct.monoidal
#check Limits.FormalCoproduct.braided
#check Limits.FormalCoproduct.inclBraided
#check Limits.FormalCoproduct.Subfamily.tensor
#check StructuralPath.join_hom
#check StructuralPath.reflect_eq
#check StructuralPath.uniform
#check StructuralPath.braided_coherence
#check StructuralPath.braided_coherence_iff
#check StructuralPath.braided_naturalIso_iff

-- Coloured braids. Realization, evaluation and the free category.
#check StructuralPath.carries_labels
#check Braid.realization_iff
#check FreeBraided.ofPath_eq
#check FreeBraided.generated
#check FreeBraided.braided
#check FreeBraided.interpret_path
#check FreeBraided.interpretBraided
#check FreeBraided.comparison
#check FreeBraided.comparisonMonoidal
#check FreeBraided.fullyFaithful
#check FreeBraided.universal
#check FreeBraided.universal_inverse

-- Why the underlying permutation cannot replace the braid.
#check ArtinBraid.generator_square_ne_one
#check Braid.double_crossing_ne_id
#check StructuralPath.route_of_braid
#check StructuralPath.permutation_not_sufficient
#check StructuralPath.permutation_coherence_iff
