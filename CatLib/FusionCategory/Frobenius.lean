module

public import CatLib.FusionCategory.Frobenius.Braided
public import CatLib.FusionCategory.Frobenius.BraidSpectrum
public import CatLib.FusionCategory.Frobenius.Coinvariants
public import CatLib.FusionCategory.Frobenius.LocalMatrices
public import CatLib.FusionCategory.Frobenius.LocalTrace
public import CatLib.FusionCategory.Frobenius.ModuleCategory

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
