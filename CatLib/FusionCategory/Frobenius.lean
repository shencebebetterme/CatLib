module

public import CatLib.FusionCategory.Frobenius.BraidedGrading
public import CatLib.FusionCategory.Frobenius.CoinvariantTwist
public import CatLib.FusionCategory.Frobenius.CoordinateTrace
public import CatLib.FusionCategory.Frobenius.DeterminantComparison
public import CatLib.FusionCategory.Frobenius.ExceptionalPlaces
public import CatLib.FusionCategory.Frobenius.FiltrationLift
public import CatLib.FusionCategory.Frobenius.FiniteAlgebraCrossing
public import CatLib.FusionCategory.Frobenius.HochschildPeriod
public import CatLib.FusionCategory.Frobenius.InvariantProjection
public import CatLib.FusionCategory.Frobenius.LocalMatrices
public import CatLib.FusionCategory.Frobenius.Meridian
public import CatLib.FusionCategory.Frobenius.ModuleCategory
public import CatLib.FusionCategory.Frobenius.MultidegreeAlgebra
public import CatLib.FusionCategory.Frobenius.SourceBasis
public import CatLib.NumberTheory.UltrametricDeterminant

/-! # Frobenius divisibility in complex fusion categories

* `Frobenius.Divisibility` is the intrinsic assertion of Theorem 1.1
  of Palcoux, Hexagon 2612.01644v1.
* `Frobenius.divisibility_of_braided` and `Frobenius.divisibility_of_pointed`
  establish special cases.
* `Frobenius.divisibility_of_exceptional_traces` reduces the general case
  to a single central generator at finitely many places per spherical
  category and pivot. The estimates at those places are open.
* `Frobenius.graded_divisibility` and `Frobenius.ModuleLink.module_divisibility`
  expose the dependencies in §9.

The source reader is `papers.FrobeniusDivisibility`.
-/
