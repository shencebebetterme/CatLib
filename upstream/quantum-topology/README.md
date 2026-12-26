# Quantum topology proofs used by CatLib

This directory contains selected Lean declarations from
[formal-math-library/quantum-topology at 4934c65](https://github.com/formal-math-library/quantum-topology/tree/4934c65b02a1a91fbdcd7ddc4a69bfd1e335ccbf/library).
Paths under `Canon/` correspond to the same paths under `library/Canon/` in that revision.
The upstream [NOTICE](NOTICE) and [attributions](ATTRIBUTION.md) are preserved verbatim
and cover the original distribution. Only the source files present here are included.
The code is licensed under [Apache 2.0](LICENSE). The upstream text license is
[CC BY 4.0](LICENSE-CC-BY-4.0).

The CatLib adaptations use Lean and Mathlib 4.35. They select proof dependencies,
remove unrelated declarations, adapt the module headers and imports, and update
the endomorphism, tensor induction and categorical APIs. The proof modules build
as part of the same Lake package. No upstream binary artifacts or statement
placeholders are used.

## Finite tensor categories

[Shimizu's nondegeneracy theorem](../../CatLib/TensorCategory/Center/CoendPairing.lean)
uses the coend pairing, dual translation, Deligne multiplication and transparent
objects from R959–961. CatLib supplies the abelian structure of the center, the
exact forgetful functor and the criterion for its own Deligne center lift.
The public statements use `HopfDouble.integrand`, Mathlib's coend and CatLib's
finite tensor category instances. The supporting proofs are private imports.

## Rank finiteness

The [weakly integral case](../../CatLib/FusionCategory/Finiteness/IntegralRank.lean)
is an independent implementation of the R221 class equation argument using
CatLib's vacuum multiplicities and integral constituents.
