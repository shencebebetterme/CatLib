module

public import CatLib.FusionCategory.Frobenius.BraidedCoinvariants
public import CatLib.FusionCategory.Frobenius.BraidedGrading
public import CatLib.FusionCategory.Frobenius.BraidSpectrum
public import CatLib.FusionCategory.Frobenius.DeterminantComparison
public import CatLib.FusionCategory.Frobenius.Hochschild
public import CatLib.FusionCategory.Frobenius.LocalMatrices
public import CatLib.FusionCategory.Frobenius.LocalTrace
public import CatLib.FusionCategory.Frobenius.ModuleCategory
public import CatLib.NumberTheory.UltrametricDeterminant

/-! # Frobenius divisibility in complex fusion categories

* `Frobenius.Divisibility` is the intrinsic assertion of Theorem 1.1
  of Palcoux, Hexagon 2612.01644v1.
* `Frobenius.divisibility_of_braided` and `Frobenius.divisibility_of_pointed`
  establish special cases.
* `Frobenius.divisibility_of_central_bounds` and
  `Frobenius.divisibility_of_local_traces` are conditional reductions.
  The general estimates are open.
* `Frobenius.graded_divisibility` and `Frobenius.ModuleLink.module_divisibility`
  expose the dependencies in §9.

The source reader is `papers.FrobeniusDivisibility`.
-/
