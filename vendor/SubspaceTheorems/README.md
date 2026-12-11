# Subspace Theorems

This directory contains the 141 Lean modules needed by
[`DiophantineApproximation.UnitEquationSeveral`](DiophantineApproximation/UnitEquationSeveral.lean)
from Ralf Stephan's [Subspace Theorems](https://github.com/rwst/Subspace-Theorems/tree/e345643c2531c6902c38d316c3490f5b55b182cc)
at revision `e345643c2531c6902c38d316c3490f5b55b182cc`. The source is distributed under the
[Apache License 2.0](LICENSE). Copyright notices and author credits are retained in each file.

CatLib uses `NumberField.finite_setOf_sum_mem_eq_one` in
[`CatLib.NumberTheory.UnitEquationFiniteness`](../../CatLib/NumberTheory/UnitEquationFiniteness.lean).
That theorem proves finiteness for every finitely generated subgroup of a number field's
unit group. The [rank theorem](../../CatLib/FusionCategory/Finiteness/RankFiniteness.lean)
applies it to the cyclotomic field and primes fixed by a modular category's rank.

## Compatibility with Mathlib 4.35.0

Upstream pins a Mathlib revision using Lean 4.35.0-rc3. CatLib keeps its own released
toolchain and Mathlib pin. The two local Lake libraries use the upstream module names.
The import closure excludes the upstream roadmap, experiments, scripts and build tools.

Modified files carry a notice after the author credit. The changes include the following.

- `ArithmeticHeights/PrekopaLeindler.lean` distinguishes the real-weight AM–GM lemma from the new Mathlib declaration.
- `ArithmeticHeights/GramCovolume.lean` and `ArithmeticHeights/SUnitTheorem.lean` import the modules defining the volume and torsion lemmas directly.
- `ArithmeticHeights/Hadamard.lean` follows the new location of the sum order.
- `ArithmeticHeights/PseudoBasis.lean` uses the multiplicative map API for principal fractional ideals.
- `DiophantineApproximation/{ApproximationDomain,EvertseLemma,FormBaseChange,ModuleCovolume}.lean` use the renamed row-independence lemma. The covolume proof also rewrites the zero fractional ideal explicitly.

Build the arithmetic theorem with `lake build DiophantineApproximation.UnitEquationSeveral`.
The [standalone client](../../Tests/UnrestrictedModularRank.lean) checks the axioms
of the unit equation and its application to modular categories.
