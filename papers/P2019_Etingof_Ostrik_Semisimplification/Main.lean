/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.CategoryTheory.Abelian.TraceRadical
public import CatLib.CategoryTheory.Semisimple.TraceQuotient
public import CatLib.CategoryTheory.Monoidal.BraidedQuotient
public import CatLib.TensorCategory.Pivotal.KaroubianSemisimplification
public import CatLib.TensorCategory.Pivotal.FunctorTransfer
public import CatLib.TensorCategory.Pivotal.DimensionScaling
public import CatLib.TensorCategory.Equivariantization.SphericalComparison
public import CatLib.TensorCategory.Pivotal.Semisimplification
public import CatLib.TensorCategory.Pivotal.TraceIdeal

/-! # On semisimplification of tensor categories

Pavel Etingof and Victor Ostrik (2019). [Source](https://arxiv.org/abs/1801.04409v4)

Construct the Karoubian semisimplification and prove compatibility with equivariantization and dimension-scaling adjoints.

[Paper 49 · scope and proofs](../../docs/papers/Foundations.md#p49)
-/

open CategoryTheory CatLib

-- Compute the ideal on summands before identifying the quotient's simples.
#check CyclicTrace.mem_radical_iff_components
#check CyclicTrace.mem_radical_iff
#check negligible_iff_entries
#check PivotalStructure.radical_tensor
#check PivotalStructure.tensor_radical
#check CyclicTrace.generators
#check CyclicTrace.simpleEquiv
#check CyclicTrace.simpleRepIso
#check CyclicTrace.gradedEquivalence
#check PivotalStructure.semisimplification
#check PivotalStructure.semisimplification_semisimple
#check PivotalStructure.semisimplification_fusion_iff

-- Theorem 2.6. Compare the two radicals on indecomposable entries.
#check indecomposable_resolution
#check indecomposable_image_lift
#check CyclicTrace.KillsNilpotents
#check CyclicTrace.trace_noniso_karoubian
#check CyclicTrace.trace_scalar_karoubian
#check CyclicTrace.mem_radical_karoubian
#check CyclicTrace.radical_entries
#check CyclicTrace.radical_eq_of_dimensions
#check PivotalStructure.rightCyclicTrace
#check PivotalStructure.right_killsNilpotents
#check PivotalStructure.mem_rightRadical_iff
#check PivotalStructure.tensor_rightRadical
#check PivotalStructure.tensorStable_of_radical_eq
#check PivotalStructure.karoubian_radical_eq
#check PivotalStructure.karoubian_tensorStable

-- The abelian structure, simple objects and induced tensor on the quotient.
#check CyclicTrace.quotient_idempotentComplete
#check CyclicTrace.quotient_schur
#check CyclicTrace.karoubianAbelian
#check CyclicTrace.karoubian_semisimple
#check CyclicTrace.isZero_project_karoubian
#check CyclicTrace.simple_project_karoubian
#check CyclicTrace.simple_iff_project
#check CyclicTrace.project_iso_karoubian
#check CyclicTrace.karoubianSimpleEquiv
#check CyclicTrace.karoubianSimpleRepIso
#check PivotalStructure.project_unit_bijective
#check PivotalStructure.project_unit_scalars_iff
#check PivotalStructure.karoubian_isMultitensor
#check PivotalStructure.karoubianSemisimplification
#check PivotalStructure.karoubian_semisimple
#check PivotalStructure.karoubian_isTensor_iff
#check PivotalStructure.karoubianTensorCategory
#check PivotalStructure.karoubian_fusion_iff

-- Remark 2.8(1) applies to any tensor-stable congruence.
#check TensorStable.quotientBraided
#check TensorStable.projectBraided
#check TensorStable.quotientSymmetric

-- Proposition 2.4 without a bound on simple classes, and Remark 2.9(2).
#check PivotalStructure.sphericalSemisimplification
#check PivotalStructure.sphericalSemisimplification_semisimple
#check PivotalStructure.sphericalSemisimplification_fusion_iff
#check CyclicTrace.killsNilpotents_of_abelian
#check CyclicTrace.hom_finite_of_kernel
#check FusionCenter.PivotalPair.Preserves.leftTrace
#check FusionCenter.PivotalPair.Preserves.rightTrace
#check FusionCenter.PivotalPair.Preserves.leftTrace_zero_iff
#check FusionCenter.PivotalPair.Preserves.killsNilpotents
#check FusionCenter.PivotalPair.Preserves.negligible_of_map_zero
#check FusionCenter.PivotalPair.Preserves.quotient_hom_finite

-- Proposition 3.15 and Remark 3.17. First descend the action, then use
-- averaging for fullness and free orbits for essential surjectivity.
#check ActionStable.quotientAction
#check ActionStable.monoidalAction
#check EquivariantObject.projectFunctor
#check EquivariantObject.projectFunctorMonoidal
#check EquivariantObject.idempotentComplete
#check EquivariantObject.finiteBiproducts
#check CyclicTrace.Invariant.stable
#check CyclicTrace.Invariant.average_pairing
#check CyclicTrace.Invariant.mem_radical_iff
#check CyclicTrace.projectFunctor_full
#check CyclicTrace.Invariant.comparison_faithful
#check CyclicTrace.projectedFreeCofan
#check CyclicTrace.project_retract
#check CyclicTrace.Invariant.comparison_equivalence
#check EquivariantObject.dual_action
#check EquivariantObject.bidual_action
#check EquivariantObject.equivariantPivot
#check EquivariantObject.equivariantPivot_leftTrace
#check EquivariantObject.equivariantPivot_rightTrace
#check EquivariantObject.equivariantPivot_spherical
#check PivotalStructure.invariant
#check EquivariantObject.negligible_iff
#check EquivariantObject.semisimplificationAction
#check EquivariantObject.semisimplificationTensorAction
#check EquivariantObject.semisimplificationComparison
#check EquivariantObject.semisimplificationComparison_map
#check EquivariantObject.semisimplificationComparisonMonoidal
#check EquivariantObject.karoubian_semisimplification_commutes
#check EquivariantObject.tensorCategory
#check EquivariantObject.semisimplification_commutes

-- Proposition 3.20, Lemma 3.21, and Corollary 3.22.
#check CyclicTrace.zero_of_indecomposable_dimensions
#check CyclicTrace.trace_scaling
#check CyclicTrace.trace_scaling_abelian
#check TensorFunctor.projectionNatIso
#check TensorFunctor.inducedTensorNatIso
#check PivotalStructure.scalarTrace
#check PivotalStructure.scalarDim
#check PivotalStructure.scalarTrace_scaling
#check PivotalStructure.functorIndex
#check PivotalStructure.DimensionScaling
#check PivotalStructure.scalarDim_map
#check PivotalStructure.induced_negligible
#check PivotalStructure.trace_rightAdjoint
#check PivotalStructure.map_negligible
#check CyclicTrace.lift
#check TensorStable.liftMonoidal
#check CyclicTrace.descendFunctor
#check PivotalStructure.semisimplifiedFunctor
#check PivotalStructure.semisimplifiedMonoidal
