# Tambara–Yamagami categories and lens spaces

Vladimir Turaev and Leonid Vainerman, [The Tambara-Yamagami categories and 3-manifold invariants](https://arxiv.org/abs/1009.1798v2).

[Reader](Main.lean) · [Axiom checks](../../Tests/TambaraYamagamiLens.lean) · [Surgery and reconstruction](../../CatLib/Models/TambaraYamagami/Lens/) · [Bicharacter proofs](../../CatLib/Algebra/Bicharacter/)

## Main results

CatLib uses the parameter τ satisfying |A|τ² = 1. In the paper's notation τ = ν/√|A|. Once the orders agree, recovering τ recovers the sign.

| Paper | Lean result | Statement |
| --- | --- | --- |
| Lemma 1.1 | `CenterData.sum`, `twist_odd`, `twist_even` | Sum the three families of twists with squared dimensions, counting each unordered pair once |
| Lemmas 2.1–2.2 | `Refines.gamma_eight`, `zeta_formula`, `zeta_eight`, `zeta_one`, `zeta_multiple` | Vanishing and eighth-root laws, including formula (3) and both special values |
| Theorem 0.3 | `stateSum_odd`, `stateSum_even` | Evaluate the lens-space sequence, including framing zero |
| Theorem 0.1(a) | `stateSum_reconstruction`, `Agree.exceptional` | Equal sequences force equal orders. Different signs require a positive power of four |
| Theorem 0.1(b) | `agree_of_stateSum`, `Agree.odd_hall` | Recover the pairing on every odd Hall subgroup and hence on each odd-primary component |
| Corollary 0.2 | `stateSum_odd_order`, `stateSum_equivalence` | In odd order recover the parameters and a linear monoidal equivalence of the realized categories |

[Theorems.lean](../../CatLib/Models/TambaraYamagami/Lens/Theorems.lean) uses equality of the state sums on the standard lens skeleta alone. No presentation, center labels, surgery formula or ordering of the finite groups is required as a hypothesis. [Comparison.lean](../../CatLib/Models/TambaraYamagami/Lens/Comparison.lean) constructs the presentation for every positive spherical pivot.

## State sums

The Lean model uses the combinatorial skeleta in the convention of [Turaev–Virelizier, §6, formula (9)](https://arxiv.org/pdf/1006.3501#page=16). The [state sum](../../CatLib/FusionCategory/LensSpace/StateSum.lean) is defined before taking the center.

* [Framing zero](../../CatLib/FusionCategory/LensSpace/LowFraming.lean) uses the sphere and cylinder regions of the product skeleton of S¹ × S². The loop contributes the dimension of a four-strand invariant space. Adjunction and sphericality give the value one. Framing one uses a sphere in S³ with two complementary balls.
* [Framings j ≥ 2](../../CatLib/FusionCategory/LensSpace/Disk.lean) use the disk with j sides identified around one loop. At the vertex the last sheet is joined across the cut to the first. Contracting the graph against any resolution of the invariant tensors gives the inverse cyclic rotation trace.
* [Induction.lean](../../CatLib/FusionCategory/LensSpace/Induction.lean) proves the surgery identity using the higher-indicator formula and forgetful–induction reciprocity. This argument applies to any spherical complex fusion category.

## From surgery to the disk

[Unknot.lean](../../CatLib/Topology/LensSpace/Unknot.lean) decomposes the unit sphere in ℂ² into the tube of the circle (a, 0) and its exterior. On their common torus the two charts interchange the coordinates. In [Surgery.lean](../../CatLib/Topology/LensSpace/Surgery.lean), the space `Space n` is a quotient of the exterior and a new solid torus. Its filling meridian runs once along the old longitude and n times around the meridian. The [zero](../../CatLib/Topology/LensSpace/Product.lean) and [one](../../CatLib/Topology/LensSpace/Sphere.lean) homeomorphisms identify the two low framings with S¹ × S² and S³.

For n ≥ 2 a meridional disk in the [single torus presentation](../../CatLib/Topology/LensSpace/Quotient.lean) maps onto the spine. Lean identifies its [complement](../../CatLib/Topology/LensSpace/Ball.lean) with an open three-ball and its [region](../../CatLib/Topology/LensSpace/Region.lean) with an open disk. The boundary map is a ↦ aⁿ. Lifting a circuit of the core [permutes all n sheets cyclically](../../CatLib/Topology/LensSpace/Monodromy.lean). The [geometric state sum](../../CatLib/FusionCategory/LensSpace/Geometry.lean) uses the fiber cardinality and this return map to compute the tensor word and the displacement of the cut. This is the input to the reconstruction theorems.

The orientation convention is fixed by the coordinates, the positive circuit and the pivotal bend. The proof uses the standard weights and the low-framing skeleta above. It does not establish invariance under changes of skeleton or the comparison for arbitrary 3-manifolds.

## Recovering the framing from the space

A marking specifies a homeomorphism from a particular surgery model. [Invariant.lean](../../CatLib/FusionCategory/LensSpace/Invariant.lean) takes only the fact that such a marking exists. At positive framing n, the greatest degree of a connected Hausdorff cover is n. At framing zero the degrees are unbounded. Their natural-number supremum recovers the framing in both cases, independently of the point where we count sheets.

The [cyclic cover](../../CatLib/Topology/LensSpace/Cover.lean) from parameter d to dk raises the circle coordinate to the kth power. It has k sheets even along the core. For the [upper bound](../../CatLib/Topology/LensSpace/Framing.lean), the projection from the solid torus at parameter one contracts to a point. Homotopy lifting gives a lift on the torus. Each collapsed boundary circle is connected, so the lift descends. A lift of the n-sheeted cover through another connected cover is open by local invertibility and closed by compactness, hence surjective on each fiber.

The resulting state sum is invariant under any homeomorphism between members of this family. [`onLens_iff`](../../CatLib/Models/TambaraYamagami/Lens/Invariant.lean) identifies agreement on all unmarked members with the equality of sequences used in Theorem 0.1. This uses the standard contractions above. Invariance of contractions for arbitrary choices of skeleton remains separate.

## Central labels

[Double.labels](../../CatLib/Models/TambaraYamagami/Center/Exhaustion.lean) constructs the three families as actual simples of the Drinfeld center. [Double.surgeryData](../../CatLib/Models/TambaraYamagami/Center/SurgeryData.lean) derives their twists and dimensions for every positive ribbon structure.

The [even objects](../../CatLib/Models/TambaraYamagami/Center/Even.lean) use an involution on the group labels. On a pair of distinct labels the crossing with the extra simple interchanges the two summands. For a single group label it acts by either square root of the inverse diagonal pairing. The [odd objects](../../CatLib/Models/TambaraYamagami/Center/Odd.lean) use a quadratic refinement and a square root of its normalized Gauss sum.

A [scalar hexagon](../../CatLib/FusionCategory/FusionMultiplicity/MonomialCenter.lean) proves coherence on arbitrary graded spaces. The [intertwining relations](../../CatLib/FusionCategory/FusionMultiplicity/MonomialSimplicity.lean) force scalar endomorphisms and [distinguish all labels](../../CatLib/Models/TambaraYamagami/Center/Distinct.lean). The sum of squared dimensions is 4|A|², accounting for every simple, including when A is trivial.

In CatLib the central crossing goes from X ⊗ Y to Y ⊗ X. The surgery convention uses the inverse of the resulting twist. The [closed crossing](../../CatLib/Models/TambaraYamagami/Center/Closure.lean) on the odd object has scalar Δ/τ. Dividing by √|A| gives the inverse twist, whose square is τ times the sum of the refinement. The [twist calculation](../../CatLib/Models/TambaraYamagami/Center/Twist.lean) also gives χ(a,b)⁻¹ for the even objects, with b = a on the diagonal.

## Normalized Gauss sums

[Lemma 2.1](../../CatLib/Algebra/Bicharacter/NormalizedGauss.lean) treats degenerate symmetric bicharacters as well. For a refinement q and power n, write R for the radical of χⁿ. The normalized sum is γ = (∑ₐ q(a)ⁿ) / √(|A|·|R|). It vanishes precisely when qⁿ restricts nontrivially to that subgroup. Otherwise its norm is one.

For homogeneous q, a [four-square change of variables](../../CatLib/Algebra/Bicharacter/FourSquares.lean) makes the fourth power of the unnormalized sum real. Take four integers whose squares sum to 2|A| − 1. Their quaternion matrix permutes A⁴ and inverts the product of the four quadratic values. Consequently a nonzero normalized sum has eighth power one.

For a perfect pairing, [averaging over translates](../../CatLib/Algebra/Bicharacter/Homogeneous.lean) produces a homogeneous refinement, including in even order. [Lemma 2.2](../../CatLib/Models/TambaraYamagami/Lens/Zeta.lean) checks formula (3) for any refinement, the vanishing test at every power, and the eighth-root alternative. The normalized sum ζ is one at n = 1 and at multiples of 8|A|. `spectrum_zeta` restores the sign and normalization of the lens sequence.

## Higher indicators of the duality object

[Remark 2.2(iii)](https://arxiv.org/pdf/1009.1798v2#page=7) uses the same sign ν = τ√|A|. The [indicator calculation](../../CatLib/Models/TambaraYamagami/Lens/Indicator.lean) starts from any positive spherical pivot. In the inverse-twist convention above, CatLib computes the inverse cyclic rotation on invariant tensors of the dual of the duality simple. The parameter n of `inverseRotationIndicator` means tensor degree n + 1. Only the third family occurs in induction of the duality simple, each label once. The odd indicators vanish, and in degree 2k > 0 the indicator is νᵏ √|Aₖ| ζₖ(χ). Dividing by √|Aₖ| gives zero or an eighth root of unity.

The printed equality in the last vanishing test of (iii) gives a false criterion. At k = 1 the zero element satisfies q(0) = 1 for every refinement, while the second indicator is nonzero. Lean checks this in `printed_failure`. The corrected `indicator_zero_iff` says that the indicator vanishes exactly when some a ∈ Aₖ satisfies **q(a)ᵏ ≠ 1**, for any fixed refinement q.

## Reconstruction argument

The squared twists of the third family are τ times the sums of the quadratic refinements. Their power sum `spectrum χ τ j` is the entire second numerator term of formula (2) at framing 2j. Translation enumerates the refinements, and character orthogonality gives the squared norm |A|·|Aⱼ| for odd j.

For |A| = md with m odd and coprime to d, the subsequence j = m + 2dℓ isolates the m-torsion. Negation pairs the nonzero elements of this odd group, so the unique value of odd multiplicity identifies the common phase. Vandermonde inversion then recovers the distribution of diagonal values. A primitive diagonal value splits off matching cyclic factors on the two sides. Their Gauss sums never vanish, so cancellation and induction give an isometry. This reconstruction uses neither a classification of finite linking forms nor the eighth-root assertion proved separately in Lemma 2.2.
