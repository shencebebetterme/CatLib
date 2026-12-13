# Frobenius divisibility for fusion categories and their module categories

[Sébastien Palcoux, Hexagon 2612.01644v1](https://hexagonmath.org/pdf/2612.01644v1) · [Lean reader](../FrobeniusDivisibility.lean) · [Client tests](../../Tests/FrobeniusDivisibility.lean)

**Partial formalization.** Lean proves Theorem 1.1 for braided complex fusion categories and for pointed complex fusion categories. It also proves Proposition 9.1 for braided categories. The general Theorems 1.1 and 1.2 are open in this development.

Import `CatLib.FusionCategory.Frobenius` and open `CatLib.Frobenius`. The reader adds the namespace `Palcoux` and indexes the results in the order of the paper.

## What the main statement means

For a complex fusion category `C` write `D = ∑ i, |i|²`, summed over its simple classes. In [Statements.lean](../../CatLib/FusionCategory/Frobenius/Statements.lean), `Divisibility C` asks for

```lean
IsIntegral ℤ (categoricalDimOfIso ℂ s ^ 2 / squaredNormOfIso ℂ u)
```

for every simple `X`, every comparison `u : X ≅ (doubleDual C).obj X`, and every family `s` of comparisons on simple representatives. CatLib supplies such comparisons and proves independence of the choices. No pivot occurs here. The conclusion means algebraic integrality in ℂ. The [pivotal argument](../../CatLib/FusionCategory/Frobenius/Pivotal.lean) gives both the positive-root form and the quotient by an arbitrary pivotal dimension. It uses torsion of the ratio between the two dimensions. The [FP corollary](../../CatLib/FusionCategory/Frobenius/Cases.lean) requires pseudo-unitarity.

`Palcoux.Theorem11` quantifies over categories with objects in `Type 1` and morphisms in `Type`. [Transport.lean](../../CatLib/FusionCategory/Frobenius/Transport.lean) passes to such a model by linear monoidal equivalence, so the conclusions of the reductions apply in arbitrary universes.

## Starting at the end of the proof

1. [TracePairing.lean](../../CatLib/FusionCategory/Frobenius/TracePairing.lean) proves that the categorical trace pairing on `End(V)` is perfect. [TraceTest.lean](../../CatLib/FusionCategory/Frobenius/TraceTest.lean) constructs its scaled inverse and proves independence of the dual bases. A tensor is this inverse exactly when its product trace against every `a ⊠ b` equals `D * tr(a ≫ b)`.
2. [Diagonal.lean](../../CatLib/FusionCategory/Frobenius/Diagonal.lean) identifies the action on `Hom(X,V) ⊗ Hom(X,V)` with `(D / d(X)) • flip`. The square is `(D / d(X))² • 1`. Mixed blocks for distinct simples vanish. [DeligneAction.lean](../../CatLib/FusionCategory/Frobenius/DeligneAction.lean) realizes the calculation in the Deligne product with reversed tensor order in the second factor. [DeligneTrace.lean](../../CatLib/FusionCategory/Frobenius/DeligneTrace.lean) proves the actual product trace test for a product pivot compatible on simple dimensions in the two factors.
3. For a column `i : X ⟶ V` with a retraction `q : V ⟶ X`, [Boundedness.lean](../../CatLib/FusionCategory/Frobenius/Boundedness.lean) reads `(D / d(X))^(2*n)` from the corresponding matrix coefficient. `isIntegral_of_bounded_diagonal` concludes integrality of the ratio. The power bound permits a fixed finite family of complex endomorphisms with coefficients in some number field. Each finite place and coordinate gets its own bound, uniform in the exponent. The [arithmetic proof](../../CatLib/NumberTheory/BoundedPowers.lean) even derives algebraicity of the extracted scalar from this finite span.
4. [Spherical.lean](../../CatLib/FusionCategory/Frobenius/Spherical.lean) produces the retract by central induction. [Reduction.lean](../../CatLib/FusionCategory/Frobenius/Reduction.lean) sphericalizes each Deligne power **once**. The resulting integral quantities are `4 * (D² / |X|²)^n` for all positive `n`. The [finite-place argument](../../CatLib/NumberTheory/PowerBounded.lean) removes the fixed factor 4.

**Why the remaining estimate matters.** In the [reader](../FrobeniusDivisibility.lean), `Palcoux.theorem11_iff_central_bounds` proves `Palcoux.Theorem11 ↔ AllCentralBounds`. The [converse](../../CatLib/FusionCategory/Frobenius/Converse.lean) uses jointly faithful blocks to construct a monic annihilator of the diagonal. Invoking this converse to justify the general estimate would be circular. The [braided proof](../../CatLib/FusionCategory/Frobenius/Braided.lean) instead lifts the braiding to the sphericalization, applies the center class equation and amplifies on braided Deligne powers.

## Two ways to finish the local argument

* [LocalMatrices.lean](../../CatLib/FusionCategory/Frobenius/LocalMatrices.lean) takes a finite-dimensional algebra over a number field, a map to the Deligne endomorphisms, and an element satisfying the closing identity. A matrix bound for left multiplication by this **one element** suffices. The basis may vary after scalar extension at each place. The absolute values in this criterion must restrict with the indicated normalization.
* [LocalTrace.lean](../../CatLib/FusionCategory/Frobenius/LocalTrace.lean) takes the word norm route. `hasContractiveDiagonal_of_expansion` combines the scalar lifts, finite expansion, closing maps and scalar action on test columns. [LocalNorm.lean](../../CatLib/FusionCategory/Frobenius/LocalNorm.lean) uses the exterior square of the summand projection as a nonzero eigenvector in the endomorphism algebra of the word. No norm on the simple summand is required. [FinitePlaceExtension.lean](../../CatLib/NumberTheory/FinitePlaceExtension.lean) extends each finite place to ℂ and proves the density needed for the cyclic shift. The unit-ball implication in `LocalTraceEstimates` also allows a change of normalization.

The second route still needs a construction of the word norms and their estimates. A norm in `WordNormBounds` assigns one size to each morphism between objects selected by a predicate. If different word presentations of a single image give different norms, one must keep the presentations as part of the objects or prove a suitable transport statement. The current estimates are stated on nonzero underlying central objects. An implementation using chosen words must also account for how these objects are presented.

## Dependency audit

| Phase | Checked in Lean | Remaining work for the manuscript |
| --- | --- | --- |
| 0–1 | Intrinsic, spherical and pivotal formulations, equivalence transport, spherical cover and tensor-power argument | The general spherical input |
| 2 | Perfect trace pairing, flip, mixed blocks, even powers and finite-place extraction | Supply the estimates independently |
| 3 · §2 | [Total-degree quotients](../../CatLib/FusionCategory/Frobenius/Coinvariants.lean) by the Artin action, unique descent, [epic multiplication and unit laws](../../CatLib/FusionCategory/Frobenius/CoinvariantProduct.lean), associativity and [braided commutativity](../../CatLib/FusionCategory/Frobenius/BraidedCoinvariants.lean) | Semisimple ind-category, multidegrees and color-preserving loops, finiteness over invariant summands, localized separability |
| 4 · §3 | [First two Hochschild boundaries](../../CatLib/FusionCategory/Frobenius/Hochschild.lean) for a monoid object with the pivotal cyclic face, including the zero composite | All degrees for the ind-algebra, comparison with derived functors and high-multidegree surjectivity in Proposition 3.1 |
| 5 · §4 | [Integral power traces imply integral eigenvalues](../../CatLib/NumberTheory/IntegralPowerSums.lean). [One-color braid spectra](../../CatLib/FusionCategory/Frobenius/BraidSpectrum.lean) are integral exactly when the ordinary characters are integral. This implies units and integral ribbon closures. | Establish the character or spectral bound, four-point periods, mixed colors and the stable lattices of Corollary 4.4 |
| 6 · §§5–7 | [Ultrametric determinant comparison](../../CatLib/NumberTheory/UltrametricDeterminant.lean), invariance under orthonormal basis change, [weighted choices, (7.2) and telescoping](../../CatLib/FusionCategory/Frobenius/DeterminantComparison.lean) given the step inequalities | Construct the norms, prove their descent, restriction and quotient laws, realize the filtration defects and prove Lemma 7.1 |
| 7 · §8 | [Sliding and represented scalar test](../../CatLib/FusionCategory/Frobenius/PartialTrace.lean), [weighted cyclic shift](../../CatLib/FusionCategory/Frobenius/CyclicShift.lean), Lemma 8.1 under the norm and lift laws, and the [finite-list estimate](../../CatLib/FusionCategory/Frobenius/PartialTraceEstimate.lean) of Lemma 8.2 | Construct the product data and representing object with its dimension, action expansion, bounds and closing identities. Prove `AllCentralBounds` or supply the local estimates. |
| 8 · §9 | [Proposition 9.1 from Theorem 1.1](../../CatLib/FusionCategory/Frobenius/Grading.lean), [unconditional braided case](../../CatLib/FusionCategory/Frobenius/BraidedGrading.lean), and [conditional Theorem 1.2](../../CatLib/FusionCategory/Frobenius/ModuleCategory.lean) | Construct the linking and parity-graded categories with the odd-object identifications (9.1) |
| 9 | Client statement checks and transitive axiom audit | Independent Palomar comparison and certification |

For Theorem 1.2, `ModuleLink` specifies the diagonal and off-diagonal block equivalences and objectwise action isomorphisms. The two-trace squared norm is well defined for the chosen presentation, positive and integral, and invariant under duality. A coherent identification with the canonical category of module endofunctors and presentation independence remain open. `ModuleLink.hasGradedCorner_of_product` derives the two neutral dimensions using a Morita partner. The odd-object identities still have to be shown for the actual normalized module dimension vector. The FP conclusion uses pseudo-unitarity of the acting category. Corollaries 1.3 and 9.2 have not been formalized here.

## Reproduce the checks

```powershell
lake build CatLib.FusionCategory.Frobenius papers.FrobeniusDivisibility results.ArithmeticOfDimensions
lake env lean Tests/FrobeniusDivisibility.lean
```

The client checks the formulas with arbitrary dual bases and simple retracts. It also rejects any exported declaration in these new modules that transitively uses an axiom outside `propext`, `Classical.choice`, and `Quot.sound`. This checks dependencies of the proved implications. Their explicit hypotheses remain mathematical obligations. No [Palomar submission](https://palomar-registry.org/how-to-submit) was made.
