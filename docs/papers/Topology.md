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

**Equation (9) for complex modular categories.** The torus involution is represented by `(S / δ)²`. Its diagonal entry at `i` equals `ν₂(i)²`, so [`torus_involution_trace`](../../CatLib/ModularFunctor/TorusSurgery.lean) gives the trace as the sum of the squares of the actual pivotal transpose traces. Both types of self-dual simple contribute one and the other simples contribute zero. This distinguishes a pairing of distinct labels from a self-dual label.

The [four-point formula](../../CatLib/ModularFunctor/HalfTwist.lean) identifies the same trace with the genus-zero twisted dimension for four vacuum insertions of characteristic `1/2`. Use the translation `Tᵢ = ζ / θᵢ` with `ζ³ = τ₊ / δ`. The cubic modular relation compares the two vacuum columns weighted by `θᵢ²` and `θᵢ⁻²`. Their product computes the S-transform of the second indicators. Squaring the half-turn column and applying orthogonality then gives the trace. The [client](../../Tests/BantayHalfTwist.lean) checks independence of the roots, including the sign of `δ`. The general finite-order mapping-class formula remains open.

<a id="p69"></a>
### 69 · Siu-Hung Ng, Andrew Schopieray and Yilong Wang, [Higher Gauss sums of modular categories](https://arxiv.org/abs/1812.11234v2) (2018)

[Lean reader](../../papers/P2018_Ng_Schopieray_Wang_HigherGaussSums/Main.lean)

**Propositions 3.3–3.4.** The [regular indicator](../../CatLib/Modular/HigherIndicatorGalois.lean) is the dimension-weighted sum of rotation traces in positive degree, its conjugate in negative degree and the global dimension at zero. For modular C, `τₐ(C) τ₋ₐ(C) = dim(C) νₐ(C)`. For spherical D, `τₐ(Z(D)) = dim(D) νₐ(D)`.

**Theorem 4.1, equations (4.10)–(4.11).** Write `τₐ = ∑ᵢ dᵢ² θᵢᵃ`. Suppose a field automorphism `σ` of ℂ satisfies `σ(θᵢ)ⁿ = θᵢ` for every simple. For its permutation `π` of the Hopf characters,

`τₐₙ = σ(τₐ) · D / σ(D) · θ_{π(1)}^(a n)`.

[`integerGaussSum_galois`](../../CatLib/Modular/HigherGaussGalois.lean) derives the transformed squared dimensions from the handle spectrum in 66 and the twist factor from 12. Multiplying the identities for a and −a cancels the twist and gives `νₐₙ = σ(νₐ) · D / σ(D)`. Both indices range over ℤ. [Cyclotomic automorphisms](../../CatLib/Modular/IntegralGaussIndex.lean) give `τₙ ≠ 0` whenever n is coprime to the twist order.

**Theorem 4.4.** For the [center of any complex spherical fusion category](../../CatLib/Modular/CenterHigherCharge.lean), the first charge is one. Normalized Galois symmetry then gives twist one at the image of the vacuum. This removes the twist correction and proves (4.16)–(4.19). Total positivity of the dimension gives `ξₙ(Z(D)) = 1` at every index coprime to the center twist order.

**Theorem 5.6.** In a premodular category, [`higherGaussSum_tannakian`](../../CatLib/Modular/TannakianGaussSum.lean) takes the paper’s presentation by a fully faithful braided functor from representations of the dual finite abelian group preserving the trivial twist. It constructs the condensate from the function algebra. At each signed index coprime to the ambient twist order, the ambient sum is the group order times the local sum, giving equal phases whenever defined. The [cancellation argument](../../CatLib/Modular/PointedAveraging.lean) works for every twist-free connected étale algebra supported on invertibles. Tensoring by a summand permutes simples, preserving the dimension and all monodromy eigenvalues. Off the centralizer the summand of the Gauss sum can therefore be written as a difference along that permutation.

**Theorem 5.8.** For a ribbon algebra in a complex modular category the [local twist level divides the ambient one](../../CatLib/Modular/LocalHigherCharge.lean). The [branching formulas from paper 19](Morita.md#p19) identify the first charges, so the Galois images of the two units have the same twist. At every signed index coprime to the ambient twist level, the local Gauss sum is nonzero and equals `σ(dim A) / (dim A)²` times the ambient one for any inverse-power automorphism. This factor is positive, hence the higher charges agree. No positivity hypothesis on the ribbon is required.

**Theorem 6.1.** [Witt invariance](../../CatLib/FusionCategory/Witt/HigherCharge.lean) holds for the positive ribbons on pseudo-unitary modular categories when n is coprime to the product of their twist orders. Use a common inverse power automorphism and a common cube root of the first charge. The [product of the positive dimension roots](../../CatLib/FusionCategory/Witt/DimensionSignature.lean) stays positive under the automorphism, so the higher phases agree. This comparison uses CatLib’s Witt group universes.

<a id="p70"></a>
### 70 · N. Reshetikhin and V. G. Turaev, [Invariants of 3-manifolds via link polynomials and quantum groups](https://doi.org/10.1007/BF01239527) (1991)

[Lean reader](../../papers/P1991_Reshetikhin_Turaev_ThreeManifoldInvariants/Main.lean)

**Partial, first Kirby move in the surgery construction.** Write `τ₊ = ∑ᵢ θᵢ dᵢ²` and `α = τ₊ / δ`. For `n` components, minus-signature `σ` and dimension-weighted link evaluation `v`, the [surgery scalar](../../CatLib/ModularFunctor/SurfaceInvariants.lean) is `δ^(-n-1) v α^σ`. The [Gauss sum product](../../CatLib/Modular/AlgebraicGaussSums.lean) gives `τ₊ τ₋ = D`. Consequently [`surgeryScalar_blowup`](../../CatLib/ModularFunctor/TorusSurgery.lean) proves invariance under both substitutions `(n, σ, v) ↦ (n+1, σ∓1, v τ±)`.

This is the scalar calculation for adjoining a distant unknot of framing `±1`. [The surgery approach, Theorem 1, p. 535](https://www.math.virelizier.com/sources/articles/EMP-3d-TQFTs.pdf#page=7) uses the same two Kirby moves with a different normalization. Its empty link has value one, while the scalar here gives `δ⁻¹`. The proof takes the change in link evaluation and signature as the specified substitutions. For a general modular category the link evaluation, its invariance under handle slides and the resulting three-manifold invariant require further work.

**Cyclic pointed categories.** For the [explicit graded model](../../CatLib/ModularFunctor/CyclicSurgery.lean), the twist on the line of residue `x` is `q^(x²)` and the Hopf pairing is `q^(2xy)`. The sum over simple colours of an integral symmetric linking matrix `A` therefore equals the quadratic Gauss sum. In the normalization of Murakami, Ohtsuki and Okada one divides by one Gauss factor per positive or negative eigenvalue. [Matrix calculations](../../CatLib/ModularFunctor/LinkingGaussSum.lean) give invariance under orientation changes, integral slides and stabilization by diagonal units. [The normalization formula](../../CatLib/ModularFunctor/LinkingSurgery.lean) gives `δ^ν · (δ · surgeryScalar)` for nullity `ν` and `δ = √N`. These statements are about matrices. The comparison of the colour sum with the ribbon functor on an arbitrary framed link and the passage to surgery manifolds remain open here.

**Self-pairings and the level-three scalar.** Every [symmetric presentation](../../CatLib/LinearAlgebra/IntegralForm/LinkingPairing.lean) of an abelian group determines a nonsingular pairing on its torsion subgroup, with the negative inverse convention. The [normalized scalar](../../CatLib/ModularFunctor/CyclicPresentation.lean) is invariant under isometries. At `N = 2` and `q = i`, [reciprocity](../../CatLib/LinearAlgebra/IntegralForm/ParityReciprocity.lean) expresses the [level-three scalar](../../CatLib/ModularFunctor/LevelThreeLinking.lean) as `(√2)^b / √|T|` times the sum of `exp(2πi ℓ(x,x))` over `x ∈ T`, where `b` is the free rank and `T` the torsion subgroup. It vanishes precisely when some element killed by two has nonzero self-pairing.

**Heegaard bounds on surface blocks.** The [handlebody state](../../CatLib/ModularFunctor/HandleVacuumLine.lean) spans a copy of the tensor unit in every genus. For a positive dagger, normalize the coefficient of a transported state by the squared length of the vacuum. [Unitary gluing](../../CatLib/ModularFunctor/HeegaardCoefficient.lean) gives absolute value at most `s^(1-g)` in genus `g`, with equality exactly when the vacuum line is preserved. For `0 < s < 1` this gives a [logarithmic lower bound](../../CatLib/ModularFunctor/HeegaardBound.lean) on the genus when the scalar is nonzero. Applying it to a particular manifold requires a splitting and a comparison with its invariant.

**Graded refinements.** For a finite abelian grading, the [lift of a character](../../CatLib/FusionCategory/Grading/CharacterRealization.lean) is the unique invertible class giving that character by double braiding. Suppose its twist is the character evaluated at a fixed element `c` with `c² = 1`. Both [graded blow-up factors](../../CatLib/ModularFunctor/GradedBlowup.lean) are supported on degree `c`. For a pointed category with simple dimensions one, the [normalized sum](../../CatLib/ModularFunctor/PointedRefinement.lean) splits over tuples with `∏ⱼ yⱼ^(Aᵢⱼ) = c^(Aᵢᵢ)`. Such [tuples](../../CatLib/ModularFunctor/CharacteristicDegrees.lean) exist for every symmetric integral matrix. Choosing one identifies the others with homomorphisms out of the presented group. Trivial character twists give the kernel equation. An involutive object of twist minus one gives the [sign grading](../../CatLib/FusionCategory/Grading/MonodromyParity.lean), hence a sum over characteristic sublinks. Identifying these degrees with spin or cohomology data on the surgery manifold requires a geometric argument.

**Comparison of individual sectors.** Equal free ranks and isometric torsion pairings yield [integral congruence after adding signed diagonal lines](../../CatLib/LinearAlgebra/IntegralForm/StablePresentation.lean). A change of generators [transports the meridian degrees](../../CatLib/ModularFunctor/CharacteristicCongruence.lean). The [quadratic weights](../../CatLib/ModularFunctor/MetricSurgery.lean) agree under that substitution, and each stabilization permits [exactly one characteristic extension](../../CatLib/ModularFunctor/SectorStabilization.lean). For a pointed modular category with simple ribbon dimensions one, this gives a [bijection matching all the normalized values](../../CatLib/ModularFunctor/IntrinsicSectors.lean). In the positive complex case with an involutive object of twist minus one this [matches characteristic sublinks](../../CatLib/ModularFunctor/SpinIsometry.lean). The bijection can depend on the chosen stable congruence.

## Cyclotomic interpolation of quantum invariants

Habiro’s [cyclotomic completion](../../CatLib/NumberTheory/Habiro/Basic.lean) uses the decreasing ideals generated by `(1 − q) ⋯ (1 − qⁿ)`. [Compatible integral polynomial approximations](../../CatLib/NumberTheory/Habiro/Interpolation.lean) characterize which families of root values come from a single element. Its values and divided derivatives at ζ belong to ℤ[ζ]. Two distinct Laurent expansions simultaneously yield all root values and the rational Taylor series at one. [An expansion at any root determines the element](../../CatLib/NumberTheory/Habiro/Injectivity.lean), as does evaluation on an infinite set of roots adjacent to a fixed root. At prime-power order the root value is the [unique p-adic limit](../../CatLib/NumberTheory/Habiro/Specialization.lean) in ℤ[ζ].

At level `k`, [the symmetric quantum factorial](../../CatLib/Models/SlTwo/Habiro.lean) converts each cyclotomic term into the Racah convention with `q = exp(2πi/(k+2))`. The values for arbitrarily high levels with `k+2` ranging over all sufficiently large powers of two determine the unified element. Producing a compatible family from surgery on a homology sphere and identifying its Taylor series with a geometric perturbative invariant remain separate problems. [Client checks](../../Tests/HabiroRing.lean) include non-domain coefficients, Laurent evaluation and integrality of the quantum factorial sum.

## Checking this collection

Run `lake build papers`, `lake env lean Tests/InfluentialTopology.lean` and `lake env lean Tests/LinkingGaussSum.lean`. The presentation, reciprocity and gluing tests are `Tests/PresentedGaussSum.lean`, `Tests/LevelThree.lean` and `Tests/HeegaardBound.lean`. The character, sublink and graded normalization checks are in `Tests/GradedSurgery.lean` and `Tests/SectorIsometry.lean`. The client derives the dimension of the empty torus and checks that the coprime higher Gauss sums define phases.
