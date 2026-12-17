/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:34:46 +08:00
-/
import CatLib.FusionCategory.Finiteness.RankSubspaces

/-! # Separating the number-field estimate from the categorical reduction -/

open CatLib CatLib.UnitEquation
universe u

example {I K : Type*} [Fintype I] [Field K] {G : Subgroup Kˣ}
    (h : HyperplaneCover G I) : (properUnitSolutions G I).Finite :=
  h.finite_properUnitSolutions

example {n : ℕ} (h : rankSubspaceEstimate n) :
    Finite (Quotient (ModularRankModel.ribbonSetoid.{u} n)) :=
  ModularRankModel.finite_of_subspace h

#print axioms UnitEquation.finite_ratios
#print axioms HyperplaneCover.finite_entries
#print axioms HyperplaneCover.finite_properUnitSolutions
#print axioms UnitEquation.independentOn_replaceRow
#print axioms UnitEquation.product_replaceRow
#print axioms SubspaceBound.hyperplaneCover
#print axioms SUnits.finite_properUnitSolutions
#print axioms rankSolutions_finite_of_subspace
#print axioms ModularRankModel.finite_of_subspace
