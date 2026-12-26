/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:38:35 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.RankFiniteness
public import CatLib.FusionCategory.Finiteness.RankSubspaces
public import CatLib.FusionCategory.Finiteness.SmallRank

/-! # Rank-finiteness of complex modular categories -/

open CatLib CatLib.FusionCenter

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
