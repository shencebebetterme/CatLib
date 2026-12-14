# Affine Weyl group geometry

This directory contains the 32 Lean modules in the import closure of
[`TauCeti.LinearAlgebra.RootSystem.Weyl.Affine.Alcove`](TauCeti/LinearAlgebra/RootSystem/Weyl/Affine/Alcove.lean)
at [Tau Ceti revision f98bd9c3c208db35fc8f57a4d28b8c152fb83008](https://github.com/TauCetiProject/TauCeti/tree/f98bd9c3c208db35fc8f57a4d28b8c152fb83008).
The source is distributed under the [Apache License 2.0](LICENSE).
Each module retains the original attribution.

CatLib uses existence and uniqueness for the affine Weyl action on open
alcoves, and its decomposition into translations and linear parts, to
construct the regular-orbit chart of a level quotient.

## Compatibility with Lean and Mathlib 4.35.0

The upstream dependency names are retained. The following files carry
modification notices.

- `Matrix/Submatrix/Basic.lean` keeps only the permutation symmetry group of a matrix.
- `RootSystem/Flip.lean` uses the Weyl group induction principle directly.
- `RootSystem/Weyl/Group.lean` and `RootSystem/Weyl/Orthogonal.lean` use the
  multiplication law for linear equivalences in this release.
- `RootSystem/Inversions/StrongExchange.lean` uses the older nonempty-set lemma.

Build with `lake build TauCeti.LinearAlgebra.RootSystem.Weyl.Affine.Alcove`.
