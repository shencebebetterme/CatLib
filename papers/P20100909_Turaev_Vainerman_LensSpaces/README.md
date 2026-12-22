# Tambara–Yamagami categories and lens spaces

Vladimir Turaev and Leonid Vainerman, [The Tambara-Yamagami categories and 3-manifold invariants](https://arxiv.org/abs/1009.1798v2).

[Reader](Main.lean) · [Axiom checks](../../Tests/TambaraYamagamiLens.lean) · [Surgery and reconstruction](../../CatLib/Models/TambaraYamagami/Lens/) · [Bicharacter proofs](../../CatLib/Algebra/Bicharacter/)

## Main results

CatLib uses the parameter τ satisfying |A|τ² = 1. In the paper's notation τ = ν/√|A|. Once the orders agree, recovering τ recovers the sign.

| Paper | Lean result | Statement |
| --- | --- | --- |
| Lemma 1.1 | `CenterData.sum`, `twist_odd`, `twist_even` | Sum the three families of twists with squared dimensions, counting each unordered pair once |
| Theorem 0.3 | `Presentation.odd_formula`, `Presentation.even_formula` | Evaluate the lens-space sequence, including framing zero |
| Theorem 0.1(a) | `Agree.card`, `Agree.exceptional`, `Agree.sign` | Equal sequences force equal orders. Different signs require a positive power of four |
| Theorem 0.1(b) | `Agree.odd_hall`, `Agree.odd_primary` | Recover the pairing on every odd Hall subgroup and hence on each odd-primary component |
| Corollary 0.2 | `Agree.odd_order`, `Agree.equivalence` | In odd order recover the parameters and a linear monoidal equivalence of the realized categories |

The unconditional reconstruction hypothesis `Agree` compares the explicit lens surgery sums at every nonnegative framing. For the 3-manifold statements, `Presentation.reconstruction` and `Presentation.equivalence` use two external results cited in [§1](https://arxiv.org/pdf/1009.1798v2#page=4). [Double.labels](../../CatLib/Models/TambaraYamagami/Center/Exhaustion.lean) now constructs the three families as actual simples of the Drinfeld center and computes their Frobenius–Perron dimensions. [Double.surgeryData](../../CatLib/Models/TambaraYamagami/Center/SurgeryData.lean) derives the twists and ribbon dimensions for any positive ribbon structure. Identification of the state sum with the center surgery expression remains an input to the topological statement. A linear order on each finite group is used only to enumerate unordered pairs.

## Central labels

The [even objects](../../CatLib/Models/TambaraYamagami/Center/Even.lean) use an involution on the group labels. On a pair of distinct labels the crossing with the extra simple interchanges the two summands. For a single group label it acts by either square root of the inverse diagonal pairing. The [odd objects](../../CatLib/Models/TambaraYamagami/Center/Odd.lean) use a quadratic refinement and a square root of its normalized Gauss sum.

A [scalar hexagon](../../CatLib/FusionCategory/FusionMultiplicity/MonomialCenter.lean) proves coherence on arbitrary graded spaces. The [intertwining relations](../../CatLib/FusionCategory/FusionMultiplicity/MonomialSimplicity.lean) force scalar endomorphisms and [distinguish all labels](../../CatLib/Models/TambaraYamagami/Center/Distinct.lean). The sum of squared dimensions is 4|A|², accounting for every simple, including when A is trivial.

In CatLib the central crossing goes from X ⊗ Y to Y ⊗ X. The surgery convention uses the inverse of the resulting twist. The [closed crossing](../../CatLib/Models/TambaraYamagami/Center/Closure.lean) on the odd object has scalar Δ/τ. Dividing by √|A| gives the inverse twist, whose square is τ times the sum of the refinement. The [twist calculation](../../CatLib/Models/TambaraYamagami/Center/Twist.lean) also gives χ(a,b)⁻¹ for the even objects, with b = a on the diagonal.

## Reconstruction argument

The squared twists of the third family are τ times the sums of the quadratic refinements. Their power sum `spectrum χ τ j` is the entire second numerator term of formula (2) at framing 2j. Translation enumerates the refinements, and character orthogonality gives the squared norm |A|·|Aⱼ| for odd j.

For |A| = md with m odd and coprime to d, the subsequence j = m + 2dℓ isolates the m-torsion. Negation pairs the nonzero elements of this odd group, so the unique value of odd multiplicity identifies the common phase. Vandermonde inversion then recovers the distribution of diagonal values. A primitive diagonal value splits off matching cyclic factors on the two sides. Their Gauss sums never vanish, so cancellation and induction give an isometry. This proves the reconstruction without assuming a classification of finite linking forms or the eighth-root assertion in Lemma 2.2.
