/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:38:35 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.CrossedRankFamily
public import CatLib.FusionCategory.Finiteness.HopfRank
public import CatLib.FusionCategory.Finiteness.ModularDataMultiplicity
public import CatLib.FusionCategory.Finiteness.RankSubspaces
public import CatLib.FusionCategory.Finiteness.SmallRankOver

/-! # Rank finiteness of braided, crossed braided, ribbon and modular categories -/

open CatLib CatLib.FusionCenter

-- Uniform bounds over algebraically closed fields of characteristic zero.
#check exists_complex_dimensions
#check exists_tensor_bound_of_dimension
#check fusionGlobalFPDim_le_of_rank_le_three_over
#check exists_tensor_bound_of_rank_le_three
#check exists_ribbon_bound_of_rank_le

-- No twist or nondegeneracy assumption on the braided input.
#check ClosedSimpleClasses.rank_sup_le
#check ClosedSimpleClasses.rank_le_centralizer_mul_fpDim
#check rank_center_le_of_braided_spherical
#check CanonicalCover.rank_twice
#check braided_globalFPDim_le_of_rank_le
#check finite_braided_dimensions_of_rank_le
#check finite_braided_quotient_iff_bounded_dimension
#check finite_braided_family_of_rank_le
#check finite_braided_quotient_of_rank_le
#check BraidedRankModel.finite
#check BraidedRankModel.finite_over
#check BraidedRankModel.exists_bound
#check BraidedRankModel.exists_bound_of_rank_le
#check finite_braided_family_of_rank_le_over
#check finite_ribbon_family_of_rank_le_over

-- A fixed finite symmetry group. No faithfulness assumption on the grading.
#check EquivariantObject.rank_le
#check Gauging.Marked.finite_family_of_rank_le
#check Gauging.Crossed.finite_family_of_rank_le
#check Gauging.Crossed.finite_classes_of_rank_le
#check Gauging.Crossed.exists_bound
#check CrossedBraiding.nonempty_crossedEquivalence_reindex_iff
#check CrossedBraiding.exists_bound
#check CrossedBraiding.CrossedEquivalence.inverse_lineator_mul
#check CrossedBraiding.CrossedEquivalence.cross_oplax

#check finite_ribbon_family_of_rank_le
#check finite_ribbon_quotient_of_rank_le

-- A model records a numbering. The equivalence relation forgets the
-- numbering and preserves the linear tensor structure, braiding and twist.
#check ModularRankModel
#check ModularRankModel.ribbonSetoid
#check ModularRankModel.finite

-- A bound on rank gives finitely many ribbon classes and possible
-- global FP dimensions. Representatives come from the given family.
#check finite_modular_family_of_rank_le
#check finite_modular_quotient_of_rank_le
#check modular_globalFPDim_le_of_rank_le
#check finite_modular_dimensions_of_rank_le

-- Equivalent criteria for finiteness of ribbon classes.
#check finite_ribbon_quotient_iff_finite_tables
#check finite_ribbon_quotient_iff_bounded_dimension
#check finite_ribbon_quotient_iff_bounded_rank_and_multiplicity

-- The class equation works for weakly integral fusion categories without
-- any braiding, and for ribbon categories with a degenerate braiding.
#check Restriction.vacuum_class_equation
#check Restriction.vacuum_fpDim_dvd
#check weaklyIntegral_globalFPDim_le_of_rank_le
#check finite_weaklyIntegral_dimensions_of_rank_le
#check finite_weaklyIntegral_tensor_family
#check finite_weaklyIntegral_tensor_family_over
#check finite_weaklyIntegral_quotient_over
#check exists_bound_weaklyIntegral

-- Fixed block count for semisimple quasi-Hopf and ordinary Hopf algebras.
#check FiniteModuleRep.card_simpleClass_eq_finrank_center
#check QuasiBialgebra.exists_bound_of_blocks
#check FiniteQuasiHopfAlgebra.finite_semisimple_rank_classes
#check FiniteHopfAlgebra.finite_semisimple_rank_classes

#check finite_weaklyIntegral_ribbon_family
#check finite_weaklyIntegral_ribbon_quotient

-- Independent proofs for weakly integral categories and small ranks.
#check ModularRankModel.finite_weaklyIntegral
#check ModularRankModel.finite_of_rank_le_three
#check finite_tensor_family_of_rank_le_three

-- The number field and its finite prime support depend only on the rank.
-- The positive weights |dᵢ|² / ∑ⱼ |dⱼ|² form a proper unit equation.
#check rankConductor
#check rankUnits_fg
#check rankSolutions
#check finite_properUnitSolutions
#check rankSolutions_finite
#check modular_rank_solution
#check modular_table_rank_solution
#check ModularRankModel.finite_iff_finite_inverseDimension
#check ModularRankModel.finite_iff_uniform_exponent
#check ModularRankModel.uniform_exponent
#check ModularRankModel.finite_of_rankSolutions

-- An alternative derivation from a subspace estimate uses hyperplane covers.
-- The theorem ModularRankModel.finite above has no such premise.
#check SUnits.prod_weight
#check UnitEquation.SubspaceBound.hyperplaneCover
#check UnitEquation.HyperplaneCover.finite_properUnitSolutions
#check rankSubspaceEstimate
#check ModularRankModel.finite_of_subspace

-- At each rank, positive braided classes with fixed S and T form a
-- finite set. Its cardinality admits no bound independent of rank.
#check ModularRankModel.Positive.finite_fiber
#check MignardSchauenburg.not_injective_rank49
#check MignardSchauenburg.unbounded_fibers
