module

public import CatLib.FusionCategory.Finiteness.ModularRank
public import CatLib.NumberTheory.SUnitSubspaces

/-!
# From the number-field subspace estimate to modular rank-finiteness

The only external premise below is a height inequality with an exceptional
union of linear subspaces. All intervening steps, including proper unit
finiteness and passage to ribbon equivalence classes, are proved here.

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
