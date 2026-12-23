# Group-theoretical Frobenius–Schur indicators

Peter Schauenburg, [A Higher Frobenius-Schur Indicator Formula for Group-Theoretical Fusion Categories](https://arxiv.org/abs/1502.02906), with the [2016 erratum](https://doi.org/10.1007/s00220-016-2770-0).

[Reader](Main.lean) · [Axiom checks](../../Tests/GroupTheoreticalIndicators.lean) · [Proofs](../../CatLib/FusionCategory/Pointed/Indicators/)

## Reading the formulas

The group is finite and the categorical formulas are over ℂ. CatLib uses the associator from `(X ⊗ Y) ⊗ Z` to `X ⊗ (Y ⊗ Z)`. Its normalized scalar `ω` is the inverse of the paper's cocycle. The subgroup product is still `ψ`. Thus the paper's πₘ is `(factor ω g m)⁻¹`. For the positive degree `m = l + 1` the induction convention gives the trace of forward rotation on the invariant tensors of the right dual.

| Source | Lean result | Content |
| --- | --- | --- |
| Proposition 2.5 | `adapted_gauge`, `gauge_algebra`, `adaptation_equivalence` | Normalized adapted cocycle, trivialized subgroup multiplication and linear tensor equivalence of the bimodule categories |
| §§2–3 | `factor_succ`, `factor_conjugate`, `twisted_regular_sum` | Integer power factors and the character sum weighted by dimensions and twists |
| Proposition 4.1 | `subgroup_indicator` | Homogeneous sum over all degrees, valid for every bimodule and arbitrary compatible subgroup cochain |
| Theorem 4.2 | `adapted` | The simple-object sum over a right coset with adapted cocycle and trivial subgroup cochain |
| (5.1)–(5.2) | `stabilizerAction`, `action_mul`, `beta_cocycle` | The action on the actual fiber and its multiplier. Right multiplication by g⁻¹s⁻¹g returns the left translate to degree g |
| Theorem 5.1 | `exists_gauged`, `gauged`, `orbit_formula` | The full weight from (5.6) and the orbit reduction with denominator the stabilizer centralizing the coset element |
| Proposition 5.2 | `Agree.equivalence`, `Inflation.comparison`, `Cyclic.cyclic_inflation` | The same simple objects and degrees, vanishing off the period, and the exponential multiplier in (5.8) |
| Corollary 5.3 | `trivial_cochain` | Both correction factors in the erratum |
| Theorem 6.1 | `double_indicator`, `double_label` | The corrected twisted-double indicator for every conjugacy-class and projective-character label |
| Proposition 6.2 | `Parity.labels`, `Parity.parity` | Bijection of labels and the sign change precisely for outside flux and degree congruent to 2 modulo 4 |

## Proof route

[Morita transport](../../CatLib/FusionCategory/Indicators/Morita.lean) gives a single spherical structure working for all objects and all powers. [Restriction to the unit](../../CatLib/FusionCategory/Center/TranslationMaps.lean) turns maps out of the transported central object into maps commuting with the subgroup actions. Their dimension is the trace of a subgroup average. The twisted regular character sum then leaves just the inverse power of each degree.

For a simple object, `HasDegree M g` selects a nonzero component. The stabilizer character is computed on this component. In `weightedTerm` the test for membership in H suffices because `power_mem` proves membership in the stabilizer. The theorem `direct` uses the left and right actions on the fiber to compute the correction without choosing an adapting cochain. The theorem `gauged` works for arbitrary adapting cochains in Theorem 5.1. The theorem `exists_gauged` constructs them from the subgroup datum with δ = 1.

[Adaptation](../../CatLib/GroupTheory/AssociatorAdaptation.lean) writes each degree as a representative times an element of H. A single gauge makes the associator trivial on G × G × H and cancels ψ on H × H, even when ψ is unnormalized. [Transport of the algebra](../../CatLib/Models/GradedVec/Twist/SubgroupGauge.lean) and [lifting bimodule actions](../../CatLib/TensorCategory/Module/BimoduleLift.lean) give the tensor equivalence over any field. The cochain calculation works for arbitrary groups with commutative coefficients.

The double calculation uses the modular indicator formula directly in the center of twisted graded vector spaces. In particular, the summand in `doubleValue` includes the inverse conjugation cochain. Omitting it would give the uncorrected preprint formula.

## The two multipliers in (5.8)

[Inflation](../../CatLib/FusionCategory/Pointed/Indicators/Inflation.lean) works for any homomorphism killing H and any normalized cocycle on its target. The equivalence preserves the underlying graded spaces and both actions. Only the power factor changes. The equivalence here is between the underlying categories. There is no assertion that it preserves the tensor structures.

For the cyclic cocycle (5.7), let k be the least nonnegative representative of the image of g, let ζ = exp(2πi/N) and write m = s · ord(p(g)). [Telescoping the powers](../../CatLib/GroupTheory/IndicatorCyclic.lean) gives the exponential multiplier ζ^(−st k²/gcd(k,N)) in [the arXiv version of (5.8)](https://arxiv.org/pdf/1502.02906#page=16). The preceding expression κ(k,−k,k)^(ts) can give a different answer.

[Cyclic.printed_indicator_failure](../../CatLib/FusionCategory/Pointed/Indicators/CyclicFailure.lean) checks a counterexample with G = ℤ/5, H trivial, trivial initial associator, p the identity, k = 2, m = 5 and t = 1. The original fifth indicator is nonzero. The first expression gives ζ² while the correct multiplier is ζ⁻⁴ = ζ. This discrepancy is separate from the corrections to Corollary 5.3 and Theorem 6.1.

The numerical examples in the paper are outside this reader.
