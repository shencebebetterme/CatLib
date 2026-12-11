module

public import CatLib.FusionCategory.Finiteness.RankSubspaces
public import CatLib.FusionCategory.Finiteness.SmallRank

/-! # Rank-finiteness of complex modular categories -/

open CatLib CatLib.FusionCenter

-- A model records a numbering. The equivalence relation forgets the
-- numbering and preserves the linear tensor structure, braiding and twist.
#check ModularRankModel
#check ModularRankModel.ribbonSetoid
#check finite_ribbon_quotient_iff_finite_tables
#check finite_ribbon_quotient_iff_bounded_dimension
#check finite_ribbon_quotient_iff_bounded_rank_and_multiplicity

-- Unconditional results include all ranks in the weakly integral case
-- and every modular category of rank at most three.
#check ModularRankModel.finite_weaklyIntegral
#check ModularRankModel.finite_of_rank_le_three
#check finite_tensor_family_of_rank_le_three

-- The number field and its finite prime support depend only on the rank.
-- The positive weights |dᵢ|² / ∑ⱼ |dⱼ|² form a proper unit equation.
#check rankConductor
#check rankUnits_fg
#check rankSolutions
#check modular_rank_solution
#check modular_table_rank_solution
#check ModularRankModel.finite_iff_finite_inverseDimension
#check ModularRankModel.finite_iff_uniform_exponent

-- The unrestricted reduction still requires an arithmetic estimate.
-- Each conditional theorem displays the remaining input explicitly.
#check SUnits.prod_weight
#check UnitEquation.SubspaceBound.hyperplaneCover
#check UnitEquation.HyperplaneCover.finite_properUnitSolutions
#check rankSubspaceEstimate
#check ModularRankModel.finite_of_rankSolutions
#check ModularRankModel.finite_of_subspace
