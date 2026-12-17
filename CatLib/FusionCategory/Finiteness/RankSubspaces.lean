/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 12:33:50 +08:00
-/
module

public import CatLib.FusionCategory.Finiteness.ModularRank
public import CatLib.NumberTheory.SUnitSubspaces

/-!
# From the number-field subspace estimate to modular rank-finiteness

This alternative proof starts with a height inequality outside a finite
union of linear subspaces. It derives proper unit finiteness and then
finiteness of ribbon classes. The unconditional `ModularRankModel.finite`
in `RankFiniteness` uses the several-variable unit equation theorem directly.

See Bruillard, Ng, Rowell and Wang, *Rank-finiteness for modular categories*,
Theorems 3.1 and 3.19.
-/

@[expose] public section
namespace CatLib
universe u

/-- At rank `n` only the cyclotomic field of the rank conductor, and the
finite set of primes above its prime divisors, enter the subspace estimate. -/
def rankSubspaceEstimate (n : ℕ) : Prop :=
  SUnits.SubspaceEstimate (rankField n) (SUnits.primesOver (rankField n) (rankConductor n))
    (SUnits.primesOver_finite _ _ (rankConductor_pos n)) (Fin n)

variable {n : ℕ}

/-- Positivity restricts the set of proper solutions of `∑ᵢ xᵢ = 1`. -/
theorem rankSolutions_finite_of_subspace (bound : rankSubspaceEstimate n) :
    (rankSolutions n).Finite :=
  (SUnits.finite_properUnitSolutions (rankField n) _ (I := Fin n)
    (hS := SUnits.primesOver_finite _ _ (rankConductor_pos n)) bound).subset fun _ hx => hx.1

/-- The Bruillard–Ng–Rowell–Wang reduction for unrestricted complex modular
categories, conditional on the number-field subspace estimate. -/
theorem ModularRankModel.finite_of_subspace (bound : rankSubspaceEstimate n) :
    Finite (Quotient (ModularRankModel.ribbonSetoid.{u} n)) :=
  ModularRankModel.finite_of_rankSolutions (rankSolutions_finite_of_subspace bound)

end CatLib
