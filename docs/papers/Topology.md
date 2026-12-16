# 65–70 · Surface blocks, torus actions and surgery

[Paper catalog](../../papers/README.md) · [Standalone applications and axiom checks](../../Tests/InfluentialTopology.lean)

A choice of fusion and braiding data imposes tests at several scales. On a sphere one can compare different orders of fusing and exchanging labels. Adding a handle gives a sum over dual pairs. On the torus the Hopf matrix acts on the simple labels. The twists of those labels also determine the factors that cancel a change in the surgery presentation.

Write `S` for the unnormalized positive Hopf matrix, `dᵢ` for the ribbon dimensions, `D = ∑ᵢ dᵢ²`, `δ² = D` and `θᵢ` for the twists. The modular statements use ribbon fusion categories with invertible `S` over an algebraically closed field, specialized to ℂ in 68–69. Dates on preprints are first submission years.

## Dependencies

```mermaid
flowchart TD
  A["65 · Recoupling and exchange"] --> M["Braided category with ribbon and modularity tests"]
  M --> V["01 · Hopf characters and fusion operators"]
  V --> H["66 · Handle spectrum and surface blocks"]
  V --> P["67 · Projective action on the torus"]
  P --> T["68 · Trace of the elliptic involution"]
  I["07 · Pivotal transpose and second indicators"] --> T
  H --> G["69 · Higher Gauss sums"]
  R["12 · Galois symmetry of twist ratios"] --> G
  M --> K["70 · Surgery normalization and framed unknots"]
```

<a id="p65"></a>
### 65 · Gregory Moore and Nathan Seiberg, [Classical and quantum conformal field theory](https://doi.org/10.1007/BF01238857) (1989)

[Lean reader](../../papers/P1989_Moore_Seiberg_ClassicalAndQuantumCFT/Main.lean)

**Categorical form, §4, equations (4.6)–(4.8).** Fusion and exchange matrices must give consistent maps for distinct paths through intermediate channels. In the multiplicity-free case [`symbol_pentagon`](../../CatLib/FusionCategory/FusionMultiplicity/Extract.lean) extracts the scalar pentagon from a natural associator on graded spaces satisfying the categorical pentagon. [Rescaling trivalent bases](../../CatLib/FusionCategory/FusionChannels/Gauge.lean) preserves it.

Conversely, for orthogonal recoupling data the [associator pentagon](../../CatLib/FusionCategory/FusionChannels/Coherence.lean) holds on arbitrary graded objects. Given invertible crossing coefficients on allowed channels satisfying both scalar hexagons, [`Recoupling.braided`](../../CatLib/FusionCategory/FusionChannels/Braiding.lean) constructs the braiding, to which the Yang–Baxter identity applies. The Lean results address the genus-zero constraints, leaving the analytic chiral vertex operators and higher-genus consistency conditions open.

<a id="p66"></a>
### 66 · Arnaud Beauville, [Conformal blocks, fusion rules and the Verlinde formula](https://arxiv.org/abs/alg-geom/9405001v1) (1994)

[Lean reader](../../papers/P1994_Beauville_ConformalBlocks/Main.lean)

**Propositions 5.9 and 6.3, categorical form.** A handle contributes `H = ⨁ᵢ Xᵢ ⊗ Xᵢᘁ`. Under the character `χₐ(i) = Sₐᵢ / dₐ` it has value `D / dₐ²`. For genus `g` and ordered boundary labels `x`, let `V` be the space of maps from the unit to the tensor product of `g` handles and these labels. Then

`D · dim V = ∑ₐ dₐ² (∏ᵢ∈x χₐ(i)) (D / dₐ²)^g`.

The [handle matrix](../../CatLib/Modular/HandleFormula.lean) is obtained from actual fusion matrices. [`surfaceBlock_verlinde`](../../CatLib/ModularFunctor/HandleBlocks.lean) identifies its vacuum coefficient with the indicated Hom dimension. This gives a dimension test for all genera, including the empty torus. In positive characteristic the equality takes place in the ground field. Identifying these algebraic spaces with geometric conformal blocks requires a separate comparison.

<a id="p67"></a>
### 67 · Volodymyr Lyubashenko, [Invariants of 3-manifolds and projective representations of mapping class groups via quantum groups at roots of unity](https://arxiv.org/abs/hep-th/9405167v2) (1994)

[Lean reader](../../papers/P1994_Lyubashenko_MappingClassGroups/Main.lean)

**Partial, §§1.3 and 6.3, closed torus.** The [projective action](../../CatLib/Modular/ProjectiveActionOver.lean) is a homomorphism from `SL(2,ℤ)` to the projective linear group in the simple-label basis. With CatLib's translation `T = diag(θᵢ⁻¹)`, the proofs give `S⁴ = D² I` and `(ST)³ = τ₋ S²`, where `τ₋ = ∑ᵢ θᵢ⁻¹ dᵢ²`. These scalars disappear in the projective action. This realizes the semisimple torus relations. Lyubashenko's coend construction, comparison of its operators with this basis, punctures and higher genera are beyond this result.

<a id="p68"></a>
### 68 · Peter Bantay, [On generalizations of Verlinde's formula](https://arxiv.org/abs/hep-th/0007164v1) (2000)

[Lean reader](../../papers/P2000_Bantay_VerlindeGeneralizations/Main.lean)

**Partial, indicator evaluation following equation (9).** The torus involution is represented by `(S / δ)²`. Its diagonal entry at `i` equals `ν₂(i)²`, so [`torus_involution_trace`](../../CatLib/ModularFunctor/TorusSurgery.lean) gives the trace as the sum of the squares of the actual pivotal transpose traces. Both types of self-dual simple contribute one and the other simples contribute zero. This distinguishes a pairing of distinct labels from a self-dual label. The twisted-dimension expression on the other side of (9) and the general finite-order mapping-class formula remain open.

<a id="p69"></a>
### 69 · Siu-Hung Ng, Andrew Schopieray and Yilong Wang, [Higher Gauss sums of modular categories](https://arxiv.org/abs/1812.11234v2) (2018)

[Lean reader](../../papers/P2018_Ng_Schopieray_Wang_HigherGaussSums/Main.lean)

**Theorem 4.1, equation (4.10) for nonnegative indices and the nonvanishing conclusion.** Write `τₐ = ∑ᵢ dᵢ² θᵢᵃ`. Suppose a field automorphism `σ` of ℂ satisfies `σ(θᵢ)ⁿ = θᵢ` for every simple. For its permutation `π` of the Hopf characters,

`τₐₙ = σ(τₐ) · D / σ(D) · θ_{π(1)}^(a n)`.

[`higherGaussSum_galois`](../../CatLib/Modular/HigherGaussGalois.lean) derives the transformed squared dimensions from the handle spectrum in 66 and the twist factor from 12. [Cyclotomic automorphisms](../../CatLib/NumberTheory/CyclotomicProjection.lean) give `τₙ ≠ 0` for every `n` coprime to the common twist order, so its higher central charge is defined. The separate indicator identity (4.11) and Witt invariance of higher charges are outside this proof.

<a id="p70"></a>
### 70 · N. Reshetikhin and V. G. Turaev, [Invariants of 3-manifolds via link polynomials and quantum groups](https://doi.org/10.1007/BF01239527) (1991)

[Lean reader](../../papers/P1991_Reshetikhin_Turaev_ThreeManifoldInvariants/Main.lean)

**Partial, first Kirby move in the surgery construction.** Write `τ₊ = ∑ᵢ θᵢ dᵢ²` and `α = τ₊ / δ`. For `n` components, minus-signature `σ` and dimension-weighted link evaluation `v`, the [surgery scalar](../../CatLib/ModularFunctor/SurfaceInvariants.lean) is `δ^(-n-1) v α^σ`. The [Gauss sum product](../../CatLib/Modular/AlgebraicGaussSums.lean) gives `τ₊ τ₋ = D`. Consequently [`surgeryScalar_blowup`](../../CatLib/ModularFunctor/TorusSurgery.lean) proves invariance under both substitutions `(n, σ, v) ↦ (n+1, σ∓1, v τ±)`.

This is the scalar calculation for adjoining a distant unknot of framing `±1`. [The surgery approach, Theorem 1, p. 535](https://www.math.virelizier.com/sources/articles/EMP-3d-TQFTs.pdf#page=7) uses the same two Kirby moves with a different normalization. Its empty link has value one, while the scalar here gives `δ⁻¹`. The proof takes the change in link evaluation and signature as the specified substitutions. Constructing the link evaluation, proving invariance under handle slides and producing the three-manifold invariant require further work.

## Checking this collection

Run `lake build papers` and `lake env lean Tests/InfluentialTopology.lean`. The client derives the dimension of the empty torus and checks that the coprime higher Gauss sums define phases.
