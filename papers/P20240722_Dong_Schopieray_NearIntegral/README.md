# Near-integral fusion

Jingcheng Dong and Andrew Schopieray · [arXiv:2407.15955](https://arxiv.org/abs/2407.15955) · [Lean reader](Main.lean) · [Tests](../../Tests/NearIntegral.lean)

## Fusion rules and the character criterion

Write ρ for the label missing from the subring, κ for the multiplicity of ρ in its square and N for the sum of squared FP dimensions in the subring.

* **Section 3.1 and Lemma 3.2.** The [fusion rules](../../CatLib/FusionRing/NearIntegral/Rules.lean) force ρ to absorb every other label on either side with multiplicity equal to that label's FP dimension. This proves integrality on the complement. The exceptional dimension d satisfies d² = κd + N, and if d is an integer then κ < N.
* **Proposition 3.3 and Theorem 3.6.** The [character proof](../../CatLib/FusionRing/NearIntegral/Characters.lean) constructs the second character by changing just the value at ρ to κ − d. Orthogonality gives uniqueness among characters distinct from the Perron character and nonzero at ρ. Conversely the disagreement at a single label forces the complement to be closed under multiplication and duality. These proofs allow noncommutative fusion rings.
* The [category version](../../CatLib/FusionCategory/NearIntegral/Basic.lean) uses a full fusion subcategory of rank one less than the ambient category over an algebraically closed field. It proves the character criterion on the fusion matrix algebra and shows that the exceptional simple generates. Every other simple occurs in its square.

## Remaining scope

The braided characterization is in progress. The general extension of higher-dimensional representations in Proposition 3.4, the complete formal codegree list and the case tables of Section 5 are outside the current reader.
