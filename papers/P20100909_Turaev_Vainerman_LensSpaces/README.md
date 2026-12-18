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

The unconditional reconstruction hypothesis `Agree` compares the explicit lens surgery sums at every nonnegative framing. For the 3-manifold statements, `Presentation.reconstruction` and `Presentation.equivalence` use two external results cited in [§1](https://arxiv.org/pdf/1009.1798v2#page=4). The first gives the simple labels, dimensions and twists of the center. The second identifies the state sum on a lens space with the center surgery expression. These are explicit hypotheses. This reader does not construct the center labels or prove the topological comparison from triangulations. A linear order on each finite group is used only to enumerate unordered pairs.

## Reconstruction argument

The squared twists of the third family are τ times the sums of the quadratic refinements. Their power sum `spectrum χ τ j` is the entire second numerator term of formula (2) at framing 2j. Translation enumerates the refinements, and character orthogonality gives the squared norm |A|·|Aⱼ| for odd j.

For |A| = md with m odd and coprime to d, the subsequence j = m + 2dℓ isolates the m-torsion. Negation pairs the nonzero elements of this odd group, so the unique value of odd multiplicity identifies the common phase. Vandermonde inversion then recovers the distribution of diagonal values. A primitive diagonal value splits off matching cyclic factors on the two sides. Their Gauss sums never vanish, so cancellation and induction give an isometry. This proves the reconstruction without assuming a classification of finite linking forms or the eighth-root assertion in Lemma 2.2.
