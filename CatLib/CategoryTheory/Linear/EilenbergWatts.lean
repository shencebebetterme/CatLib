/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 23:17:52 +08:00
-/
module

public import CatLib.CategoryTheory.Linear.EilenbergWatts.Balanced

/-! # Eilenberg–Watts for unrestricted modules (EGNO 2.5.5)

Evaluation at the regular left module identifies right exact linear
endofunctors preserving filtered colimits with central bimodules. Under
the inverse equivalence, composition corresponds to tensor product over
the algebra.

For narrower imports use the following modules under
`CatLib.CategoryTheory.Linear.EilenbergWatts`.

* `Colimits` proves preservation of all colimits from finite and filtered ones.
* `CentralBimodule` defines the linear category of bimodules.
* `Evaluation` constructs the fully faithful evaluation functor.
* `Equivalence` proves the linear monoidal equivalence `eilenbergWatts`.
* `Balanced` gives the tensor product universal property and its naturality.
-/
