# Class field theory for cyclotomic descent

This directory contains the 75 Lean modules in the import closure of
[`Lib.ClassField.Global.AlbertBrauerHasseNoether`](src/Lib/ClassField/Global/AlbertBrauerHasseNoether.lean).
They come from the [compact edition at revision `72fead10`](https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh-compact).
The upstream [license](LICENSE), [notice](NOTICE) and [Mathlib attribution](ATTRIBUTION.md)
are preserved. The attribution file covers the entire upstream distribution.

CatLib uses the cohomological local-to-global theorem
`albert_brauer_hasse_noether` in its [cyclotomic splitting argument](../../CatLib/NumberTheory/CyclotomicSplitting).
For a class represented over a finite extension, CatLib kills the local
obstructions by enlarging the cyclotomic field. This supplies the arithmetic
step in [EGNO 9.3.13](../../CatLib/FusionCategory/Sphericalization/CyclotomicBasis.lean).
The proof does not assume GRH. The import closure contains neither the upstream
main theorem nor its statement file. Only the proof of the matrix descent
theorem needs the imported class field theory.

## Lean integration

The pinned Mathlib revision is `56a005855ea17e0b0958f73ec801ae140b0a1679`
(v4.35.0), the same revision used upstream. The `Lib` target in the
[Lake configuration](../../lakefile.toml) retains the upstream elaboration
and stack limits. Each copied file carries a modification notice. We added
`module`, public imports and an exposed public section to make the files
usable by modular Lean code. Further changes concern these declarations.

* `ZpowSum` and `HolomorphicIntegral` import the bodies of the Mathlib
  definitions of the root discriminant and contraction of a measure.
* `RingActions` imports the adic completion definitions, gives the ring
  homomorphism underlying evaluation explicitly and applies
  `evalₐ_liftRingHom` to prove its evaluation formula.
* `ContinuousCocycles` and `ValuationPair` attach the default proof parameters
  to the declarations that use them so Lean exports their tactic constants.
  `U.det` gives the matrix determinant explicitly.
* In `ExtendCharacter.cokerKerIndex_mul_of_exact` the two factors and their
  composite in the index calculation are identified explicitly.

Build the imported theorem with
`lake build Lib.ClassField.Global.AlbertBrauerHasseNoether`. Run
`lake env lean Tests/EGNOClassField.lean` to audit the theorem and the declarations
affected by the compatibility edits.
