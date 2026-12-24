# Near-integral fusion

Jingcheng Dong and Andrew Schopieray · [arXiv:2407.15955](https://arxiv.org/abs/2407.15955) · [Lean reader](Main.lean) · [Tests](../../Tests/NearIntegral.lean)

## Fusion rules and the character criterion

Write ρ for the label missing from the subring, κ for the multiplicity of ρ in its square and N for the sum of squared FP dimensions in the subring.

* **Section 3.1 and Lemma 3.2.** The [fusion rules](../../CatLib/FusionRing/NearIntegral/Rules.lean) force ρ to absorb every other label on either side with multiplicity equal to that label's FP dimension. This proves integrality on the complement. The exceptional dimension d satisfies d² = κd + N, and if d is an integer then κ < N.
* **Proposition 3.3 and Theorem 3.6.** The [character proof](../../CatLib/FusionRing/NearIntegral/Characters.lean) constructs the second character by changing just the value at ρ to κ − d. Orthogonality gives uniqueness among characters distinct from the Perron character and nonzero at ρ. Conversely the disagreement at a single label forces the complement to be closed under multiplication and duality. These proofs allow noncommutative fusion rings.
* The [category version](../../CatLib/FusionCategory/NearIntegral/Basic.lean) uses a full fusion subcategory of rank one less than the ambient category over an algebraically closed field. It proves the character criterion on the fusion matrix algebra and shows that the exceptional simple generates. Every other simple occurs in its square.

## Higher-dimensional representations and formal codegrees

* **Proposition 3.4.** The [complementary subring](../../CatLib/FusionRing/NearIntegral/Subring.lean) has an additive projection that deletes the ρ coordinate. A non-Perron irreducible representation annihilates the projection of ρ². Its composite with the projection is therefore a [unique irreducible extension](../../CatLib/FusionRing/NearIntegral/Extension.lean) killing ρ. Conversely, [every finite-dimensional irreducible](../../CatLib/FusionRing/NearIntegral/Representations.lean) killing ρ restricts to a non-Perron irreducible, and the others are precisely the two one-dimensional characters from Proposition 3.3.
* **Corollary 3.5, corrected.** The [codegree list](../../CatLib/FusionRing/NearIntegral/Codegrees.lean) consists of the values on all non-Perron irreducibles of the complement, together with N + d² and N + (κ − d)². Removing the numerical value N, as in the [printed statement](https://arxiv.org/pdf/2407.15955#page=13), can lose a codegree. In the [Ising ring](../../CatLib/FusionRing/NearIntegral/Ising.lean) the character taking values (1, 0, −1) on weights (0, 1, 2) has codegree 2 = N. Both exceptional characters have codegree 4.

## Spherical structures and the Müger center

* **Lemma 4.1.** Every complex near-integral fusion category admits a spherical structure and has a pseudo-unitary Galois conjugate. The [proof](../../CatLib/FusionCategory/NearIntegral/Spherical.lean) works in the spherical cover. A [quadratic comparison](../../CatLib/FusionRing/NearIntegral/Quadratic.lean) uses the integral quotient of the global dimensions and bounds on the signed fusion coefficients to identify an automorphism carrying the intrinsic dimension to the FP dimension.
* **Lemma 4.8 and Proposition 4.9.** The [braiding results](../../CatLib/FusionCategory/NearIntegral/Braiding.lean) test transparency on the single generator ρ. Away from ρ this is equivalent to trivial twist, or intrinsically to equality of Drinfeld and FP dimensions. Every fully faithful braided embedding of a Tannakian fusion category lands in the Müger center. For nonsymmetric braidings the center is itself Tannakian.

## The summand for the negative character

* **Equations (18)–(19) and Lemma 4.2.** The [negative character](../../CatLib/FusionCategory/NearIntegral/NegativeCharacter.lean)
  agrees with FP dimension except at ρ, where its value is κ − d.
  Its formal codegree is N + (κ − d)². In the weakly integral case
  Lean constructs a positive spherical structure and the unique simple
  summand of the induced unit corresponding to this character. Its
  underlying FP dimension is d²/N = 1 + κd/N. Since κ < N and the unit
  already occurs once, there is no room for a copy of ρ.
* The [dimension comparison](../../CatLib/FusionCategory/Center/WeakTransfer.lean)
  works with any spherical structure on a weakly integral fusion category.
  The pivotal dimension of a character summand equals its FP dimension,
  and both equal the global FP dimension divided by the formal codegree.
  In particular the vanishing in Lemma 4.2 holds for every spherical pivot.
* **Lemmas 4.2 and 4.3 together.** Whenever the spherical dimension of ρ
  equals d, the multiplicity of ρ in the restriction of this summand is
  exactly ⌊κ/N⌋. In the irrational case the division is exact and the
  remaining summand is just the unit. Weak integrality is equivalent
  to κ < N.
* **A consequence in the center.** Let T consist of the central objects
  whose underlying objects have no copy of ρ. The
  [centralizer T′](../../CatLib/FusionCategory/NearIntegral/OrdinaryCentralizer.lean)
  has a simple generator b with multiplicity ⌊κ/N⌋ at ρ. A central simple
  belongs to T exactly when it centralizes b. Thus T′ lies in T exactly
  in the weakly integral case. In that case b has trivial twist and
  nonnegative integral Drinfeld dimension, so
  [T′ is Tannakian](../../CatLib/FusionCategory/NearIntegral/TannakianCentralizer.lean).
  Conversely a Tannakian T′ lies in T by double centralization.

## Irrational global dimension

* **Lemma 4.3.** The [divisibility proof](../../CatLib/FusionCategory/NearIntegral/Divisibility.lean) uses central induction to realize the ratio of two conjugate global dimensions as the dimension of an object. Its multiplicity at ρ is κ/N. This proves N ∣ κ without a braiding assumption. The proof also checks the equivalence of integrality for the categorical and FP global dimensions.
* **Proposition 4.10, intrinsic conclusions.** The [braided irrational case](../../CatLib/FusionCategory/NearIntegral/Fibonacci.lean) gives κ FPdim(ρ) ≤ 2N by conjugating the twist equation to the positive root. Consequently N = κ = 1, the category has rank two and ρ ⊗ ρ ≅ 𝟙 ⊕ ρ. Every ribbon structure is modular and its exceptional twist is a primitive fifth root of unity.
* **Proposition 4.10, braided equivalence.** The [categorical theorem](../../CatLib/FusionCategory/NearIntegral/Adjoint.lean) identifies C with a Galois conjugate of the full adjoint subcategory of SU(2) at level three. The [target](../../CatLib/Models/SlTwo/Fibonacci.lean) uses the Racah model with its restricted braiding and the conjugate of q = exp(πi/5). Lean checks that q² is a primitive fifth root. [At every level](../../CatLib/Models/SlTwo/Adjoint.lean) the adjoint objects have exactly the even weights as simple constituents.
* In a [normalized basis](../../CatLib/FusionCategory/Fibonacci/BraidedForm.lean) the crossing eigenvalues on the two channels are z² and z, with −z a primitive fifth root. The [hexagon](../../CatLib/FusionCategory/Fibonacci/Hexagon.lean) determines all remaining coefficients from z. [Scalar conjugation](../../CatLib/FusionCategory/Fibonacci/GaloisOrbit.lean) matches the two sets of coefficients. The [recognition theorem](../../CatLib/FusionCategory/FusionChannels/BraidedRecognition.lean) extends these comparisons to a linear braided equivalence. This last argument applies to arbitrary multiplicity-free rules over an algebraically closed field, with morphisms in `Type 0`.

### Proposition 4.4 for a pointed complement

For an irrational global FP dimension, [`commutative_of_pointed_complement`](../../CatLib/FusionCategory/NearIntegral/PointedCommutativity.lean) proves commutativity of the whole Grothendieck ring when every simple other than ρ is invertible. This recovers the irrational near-group implication in [Izumi, Theorem 3.9](https://arxiv.org/pdf/1512.04288#page=20) in this setting. The proof does not assume unitarity or a braiding.

1. For an invertible g other than the unit, the multiplicity of g in F I(1) is one. In the [induction formula](../../CatLib/FusionCategory/NearIntegral/PointedInduction.lean), only the exceptional label contributes. Consequently some simple B in the center contains both g and the unit once after forgetting.
2. The multiplicity of the unit gives a one-dimensional [character](../../CatLib/FusionCategory/Center/CharacterDescent.lean). Its [codegree](../../CatLib/FusionCategory/NearIntegral/PointedCodegree.lean) is N + χ(ρ)². Either χ(ρ) vanishes or it is one of the two quadratic roots. Comparing the spherical dimension of B and its conjugate bounds the number of ordinary summands by two.
3. The two summands are already accounted for. Hence the class of F(B) is 1 + g + mρ. The half-braiding makes this class central. The exceptional class commutes with all simples by the fusion rules, so g is central.

### Proposition 4.4 for an arbitrary complement

Let B range over the distinct simple summands of I(1), let v(B) be their multiplicities there and let n(B) count copies of ρ in F(B). The [induction criterion](../../CatLib/FusionCategory/NearIntegral/CommutativityCriterion.lean) gives

* ∑ v(B)n(B) = κ and ∑ n(B) ≤ κ for every near-integral category over ℂ.
* If the global FP dimension is irrational, ∑ n(B) = κ exactly when the Grothendieck ring is commutative.

The difficult direction requires ruling out v(B) > 1 with n(B) = 0. The [Galois conjugate](../../CatLib/FusionCategory/NearIntegral/GaloisRestriction.lean) of the pivotal constituent restricts to 1 + mρ with m nonzero. If n(B) = 0 then the underlying dimension of B is an integer. The [transfer calculation](../../CatLib/FusionCategory/Center/FixedTransfer.lean) gives a scalar action of 1 + mρ on the multiplicity space of B. The fusion rules then force the [pivotal character](../../CatLib/FusionCategory/NearIntegral/InducedMultiplicity.lean) on this space and v(B) = 1.

The last step uses a [general criterion](../../CatLib/FusionCategory/Center/MultiplicityFree.lean) for pivotal fusion categories over ℂ. The Grothendieck ring is commutative exactly when I(1) is multiplicity-free.

### Restrictions on a possible counterexample

Assume the global FP dimension is irrational and put m = κ/N. This is a positive integer. For **every** repeated constituent B the following hold.

* [RepeatedTransfer](../../CatLib/FusionCategory/NearIntegral/RepeatedTransfer.lean) shows that ρ acts by zero on the multiplicity space. If the action had a nonzero eigenvalue, the eigenline would be stable under every transfer and hence every endomorphism of I(1). Simplicity of B then forces v(B) = 1.
* [RepeatedDivisibility](../../CatLib/FusionCategory/NearIntegral/RepeatedDivisibility.lean) gives κ dim(B) = n(B) dim(C). The quotient dim(C)/dim(B) is an algebraic integer by modularity of the center. Thus n(B) divides κ.
* [RepeatedRatio](../../CatLib/FusionCategory/NearIntegral/RepeatedRatio.lean) proves n(B) ≥ m v(B). The [restricted induced unit](../../CatLib/FusionCategory/Center/TransferAverage.lean) acts by v(B) κ/n(B). Its ρ² term vanishes, so the [Perron bound](../../CatLib/FusionCategory/Center/TransferPerron.lean) for the remaining object gives v(B) κ/n(B) ≤ N.

The weighted count now forces a further constituent outside B, the unit and the Galois constituent. Its exceptional multiplicity is not divisible by n(B). The sum of squared vacuum multiplicities therefore gives [rank at least v(B)² + 3](../../CatLib/FusionCategory/NearIntegral/RepeatedBounds.lean). This proves Proposition 4.4 through rank six. In every rank, the unweighted sum either equals κ or is at most κ − 2m. These bounds are additional deductions from the induction argument.

### The contributions from all one-dimensional characters

[ExceptionalPair](../../CatLib/FusionCategory/NearIntegral/ExceptionalPair.lean) isolates the two multiplicity-one summands whose characters are nonzero at ρ. Their characters coincide on the complement and their categorical dimensions add up to dim(C)/N. On every other summand B, including those of multiplicity one, [the same projection argument](../../CatLib/FusionCategory/NearIntegral/Annihilator.lean) gives a positive integer t dividing N with N dim(B) = t dim(C). Thus the formal codegree is N/t.

[TransferLines](../../CatLib/FusionCategory/Center/TransferLines.lean) identifies multiplicity-one summands with ring characters. When an integer codegree occurs on just one such summand, every value of that character is an integer by Galois invariance. [TransferCoordinates](../../CatLib/FusionCategory/Center/TransferCoordinates.lean) recovers the simple coefficients of any class from traces on the multiplicity spaces. For a central class, subtracting the scalar on a chosen block removes that block from every coordinate calculation.

### The exceptional block of a repeated constituent

There is also a constraint on *where* the ordinary dimensions can occur. The [diagonal trace formula](../../CatLib/FusionCategory/Center/InductionBlock.lean) computes the trace of an arbitrary endomorphism of I(1) compressed to the summand indexed by i. It is the full trace times dim(i)²/dim(C). The proof uses the transfer basis and verifies that each nonunit loop has trace zero on every summand separately.

For a repeated B choose one copy in I(1). The [projection onto ρ ⊗ 1 ⊗ ρ*](../../CatLib/FusionCategory/NearIntegral/InductionCut.lean) preserves this copy because its matrix idempotent has zero coefficient at the exceptional transfer. Write Y for the image of this projection on F(B). The [restricted crossings](../../CatLib/FusionCategory/NearIntegral/CutCrossing.lean) give Y ⊗ i ≅ i ⊗ Y for every ordinary simple i. The [multiplicity estimate](../../CatLib/FusionCategory/NearIntegral/CutBound.lean) uses all v(B) copies simultaneously.

[repeated_profile](../../CatLib/FusionCategory/NearIntegral/RepeatedProfile.lean) proves the following for irrational global FP dimension. Write yᵢ for the multiplicity of i in Y and t for the ordinary FP dimension ∑ᵢ≠ρ yᵢ dᵢ.

* yρ = n(B) and v(B)yᵢ ≤ dᵢ for i ≠ ρ. In particular no invertible simple occurs in Y.
* t is a positive integer dividing N and κt = n(B)N. Thus n(B) is a multiple of κ/N. The ordinary part outside Y also has dimension t, by the dimension formula for B.

### Full faithfulness on the exceptional sector

[translation_iff](../../CatLib/FusionCategory/NearIntegral/Translation/Full.lean) applies to the irrational case in every rank. Take arbitrary objects X and Y of the ordinary subcategory. A map X ⊗ ρ → Y ⊗ ρ is of the form g ⊗ id for a unique g : X → Y exactly when it respects the right action. The test uses all maps ρ ⊗ i → ρ for ordinary simple i, with the associators inserted.

1. [Average the ordinary transfers](../../CatLib/FusionCategory/NearIntegral/Translation/Projection.lean) with dimension weights and divide by N. On the exceptional summand of the induced unit this gives a projector of trace dim(ρ)²/N.
2. [Split the projector](../../CatLib/FusionCategory/NearIntegral/Translation/Fixed.lean) and compare the two conjugates. Its image has ordinary dimension one and exactly κ/N copies of ρ.
3. [Close a right module intertwiner](../../CatLib/FusionCategory/NearIntegral/Translation/Intertwiner.lean) X ⊗ ρ → ρ around i. This realizes its mate as a fixed vector. The unit already supplies the full ordinary dimension, so every nonunit ordinary simple gives zero. Semisimplicity and rigidity then give the statement for arbitrary X and Y.

The [one-simple bimodule](../../CatLib/FusionCategory/NearIntegral/Translation/Sector.lean) consists of all finite sums of ρ, with both actions inherited from the ambient category. [sector_equivalence](../../CatLib/FusionCategory/NearIntegral/Translation/Dual.lean) proves that every right module endofunctor is a left translation up to module isomorphism. Evaluation at ρ detects transformations, and the preceding criterion supplies their unique preimages. [FullTranslation](../../CatLib/FusionCategory/Morita/FullTranslation.lean) then applies equality of the global FP dimensions of a category and its dual. To use CatLib's left-module convention the formal statement reverses both actions. Thus the ordinary category is self-dual at this module with the specified translations.

### Proposition 4.4 through rank seven

The [four-constituent argument](../../CatLib/FusionCategory/NearIntegral/FourConstituents.lean) treats a hypothetical repetition in rank seven. The vacuum multiplicities must be 1, 1, 2, 1. After the unit and its Galois partner, write b and c for the two exceptional multiplicities. Subtracting the first three contributions from the dimension of induction shows that c divides κ as well as b. The equation c + 2b + m = κ then gives κ ≤ 12m, hence N ≤ 12.

At most two of the six ordinary simples can now have dimension greater than one. In the nonpointed case the group of invertibles has order four or five, so they commute. The exceptional label is central. A [fusion ring lemma](../../CatLib/FusionRing/Commutativity.lean) shows that a pairwise commuting family missing at most two basis elements forces commutativity. Indeed cyclicity of the trace leaves at most one possible coordinate for certain commutators, and FP dimension forces it to vanish. [RankSeven](../../CatLib/FusionCategory/NearIntegral/RankSeven.lean) applies this criterion and also gives the result in any rank with at most two noninvertible ordinary simples and abelian invertibles.

### Commutator test in all ranks and an application in rank eight

Suppose multiplication by [F I(1)] acts on a nonzero commutator by the integer λ. [CommutatorTransfer](../../CatLib/FusionCategory/Center/CommutatorTransfer.lean) detects it on a multiplicity space of dimension v > 1. The [obstruction](../../CatLib/FusionCategory/NearIntegral/CommutatorObstruction.lean) then gives a central ordinary class with t dividing N, multiplicities bounded by dᵢ/v and λt = vN.

[ThreeCycle.impossible](../../CatLib/FusionCategory/NearIntegral/ThreeCycle.lean) excludes both integral noncommutative tables in [Palcoux, Theorem 1.1](https://hexagonmath.org/pdf/2612.01122v1#page=2) as complements in the irrational case. The proof uses the translations by g and the dimensions alone. In that numbering the seven ordinary dimensions are 1,1,1,3,d,d,d. The two tables have d = 2,4. Left and right multiplication by g cycle the final three labels in opposite directions.

The commutator with any of those three labels has λ = 6 by counting fixed points. Rank eight forces v = 2. Thus t = N/3 = 4 + d². The invertibles have multiplicity zero in the ordinary class and the final three multiplicities are equal. Consequently 3 divides t, impossible for every integer d. The exhaustiveness of the rank-seven census is a separate input to any deduction covering all rank-eight categories.

### Proposition 4.4 through rank eight

[RankEight](../../CatLib/FusionCategory/NearIntegral/RankEight.lean) proves commutativity through rank eight independently of the table census. Rank counts all simples, including ρ. The proof assumes irrational global FP dimension throughout.

A [hypothetical repetition](../../CatLib/FusionCategory/NearIntegral/Eight/Pattern.lean) in rank eight gives vacuum multiplicities 1, 1, 2, 1, 1. After the exceptional pair, write t, b, c for the ordinary dimensions in the three projected summands, with b ≥ c. They divide N and satisfy 1 + 2t + b + c = N. [Bounding the three codegrees](../../CatLib/FusionCategory/NearIntegral/Eight/Sizes.lean) by 18, 9 and 24 gives a finite search.

* For b = c, [dimension enumeration](../../CatLib/FusionCategory/NearIntegral/Eight/Dimensions.lean) leaves just 1,1,1,1,2,2,3. The four invertibles commute and fix the unique simple of dimension three on both sides. The commuting family thus misses at most two simples.
* For b ≠ c, the two remaining character rows are integral. [Orthogonality](../../CatLib/FusionCategory/NearIntegral/Eight/Orthogonality.lean), the [fusion traces](../../CatLib/FusionCategory/NearIntegral/Eight/Data.lean) and the [central class of the projection](../../CatLib/FusionCategory/NearIntegral/Eight/Profile.lean) give a [single candidate](../../CatLib/FusionCategory/NearIntegral/Eight/Candidate.lean) with (N,t,b,c) = (36,12,9,2). Its ordinary dimensions are 1,1,1,2,2,3,4. A nonidentity invertible has predicted trace two, yet it [fixes](../../CatLib/FusionCategory/NearIntegral/Eight/Fixed.lean) the simples of dimensions three and four as well as ρ.

Lean checks both the completeness of the searches and their outputs by kernel reduction.

### Odd-dimensional complements through ambient rank thirteen

[OddDimension](../../CatLib/FusionCategory/Dimension/Odd/Perron.lean) applies to any complex fusion category of odd integer FP dimension N. The exponent is odd, so squaring the twists is a Galois operation. The [indicator formulas](../../CatLib/FusionCategory/Dimension/Odd/Duality.lean) then exclude every self-dual nonunit simple. In X ⊗ X* the unit occurs once and all other constituents occur in dual pairs. Thus all simple dimensions are odd and each nonunit pair contributes 2 modulo 16 to the global dimension. In particular N is congruent to the rank modulo 16.

Apply the same pairing to the induced unit in the center. For each nonunit pair let v denote its vacuum multiplicity and t its simple dimension. Then the rank is 1 + 2∑v² and N = 1 + 2∑vt, with each t dividing N. Through rank twelve a repetition would give one pair with v = 2 and at most one other contributing pair with v = 1. [The divisibility and congruence](../../CatLib/FusionCategory/Dimension/Odd/Small.lean) exclude both possibilities.

[Applying this to the complement](../../CatLib/FusionCategory/NearIntegral/Odd.lean) proves commutativity when N is odd and the ambient rank is at most thirteen. It also gives the ambient rank modulo 16 as N + 1 in every rank. These results allow rational global FP dimension.

### Central lifts, dominance and braidings

Two [centralizing restrictions](../../CatLib/FusionCategory/Center/DominantPair.lean) give a braiding whenever they are both dominant. The underlying reason is [naturality](../../CatLib/FusionCategory/Center/DominantCentralizer.lean). Each crossing is the inverse of a crossing in the other family. Every underlying morphism therefore respects these crossings. The condition extends to subquotients by exactness.

Over any algebraically closed field of characteristic zero, if X and Y in the center both contain ρ after forgetting, then trivial double braiding between them gives a braiding on C. If κ > 0 and X,Y are simple, even scalar double braiding suffices. Indeed Y ⊗ Y* still contains ρ on restriction and centralizes X. Thus a [simple product](../../CatLib/FusionCategory/NearIntegral/CentralizingObjects.lean) X ⊗ Y already suffices. These conclusions allow rational global dimension.

In the irrational case let T consist of central objects whose underlying objects are ordinary. Let z be the Galois image of the unit for an automorphism exchanging the two dimension roots. The [Galois centralizer criterion](../../CatLib/FusionCategory/Dimension/GaloisCentralizer.lean) identifies T with the centralizer of z, and its centralizer T′ with the fusion subcategory generated by z. For every fusion subcategory E of the center, Lean checks the following facts.

* [Restriction to E](../../CatLib/FusionCategory/NearIntegral/Spectrum/Restriction.lean) is dominant exactly when E is not contained in T. It is full exactly when E misses z. In particular, every nonunit summand of the induced unit generates a subcategory containing z.
* [Fullness is equivalent to dominance on E′](../../CatLib/FusionCategory/NearIntegral/CentralRestrictions.lean). If restriction to E is both full and dominant, E is the image of a braiding section.
* If the Grothendieck ring is noncommutative, [every E](../../CatLib/FusionCategory/NearIntegral/Spectrum/Dominance.lean) lies inside T or contains T′. Two simple central objects with ρ in both restrictions must have nonscalar double braiding.

### A discriminant obstruction in any rank

Let the ordinary category have odd FP dimension N. In its center take a nonunit simple B with dimension t, vacuum multiplicity v and formal codegree f = N/t. Suppose that B and its dual are the only simples with those two invariants. If 4 does not divide v, [the discriminant theorem](../../CatLib/FusionCategory/Dimension/Odd/Discriminant.lean) gives a squarefree divisor of vf congruent to 3 modulo 4. For v = 1 or 2 that divisor divides f.

The [restricted row](../../CatLib/FusionCategory/Dimension/Odd/Rows.lean) W is the normalized Hopf row of B multiplied by the restriction matrix. Its squared norm is vf and its bilinear square is zero. [Galois conjugation](../../CatLib/FusionCategory/Dimension/Odd/Orbit.lean) either fixes W or exchanges it with its complex conjugate. The entries of fW are algebraic integers. For each such entry z, the nonnegative integer −(z − z̄)² is 0 or 3 modulo 4. Products of any two of these integers are squares. Summing over one representative of each nonunit dual pair gives vf³, so their [common squarefree part](../../CatLib/NumberTheory/QuadraticOrbit.lean) is 3 modulo 4. This restriction applies independently of near-integrality.

### Proposition 4.4 in arbitrary rank under arithmetic hypotheses

[Squarefree](../../CatLib/FusionCategory/NearIntegral/Squarefree.lean) proves commutativity when κ = mN, gcd(m,N) = 1 and Δ = m²N + 4 is squarefree. In particular this covers κ = N with N + 4 squarefree. The proof also constructs a lift to the Drinfeld center for every ordinary simple. It assumes irrational global FP dimension and uses no classification of the complement.

1. Let x be the pivotal dimension of ρ, let σ exchange the quadratic roots and put L = 1 + mx. The [Galois row](../../CatLib/FusionCategory/NearIntegral/Spectrum/Column.lean) indexed by the conjugate vacuum z has entries E = Lσ(d) for simple dimensions d in the center. Write d = a + bx using the ordinary dimension a and exceptional multiplicity b. Then E = a + cx for c = ma − b. When a > 0, the signed permutation of columns has positive sign at that label, so c ≥ 0.
2. Both E/d and d/E are algebraic integers. Put Q = a² + Nbc. The [trace calculation](../../CatLib/FusionCategory/NearIntegral/Spectrum/Arithmetic.lean) gives L(d/E)² + 2 + L⁻¹(E/d)² = Δ((a² + Nb²)/Q)². Squarefreeness implies Q divides a² + Nb² and, by the exchanged calculation, a² + Nc². Thus b = 0, c = 0 or b = c. For a = 0 the ratio is −1. These are the [four eigenvalues](../../CatLib/FusionCategory/NearIntegral/Spectrum/Extreme.lean) L, L⁻¹, 1 and −1.
3. Write P for the sum of squared dimensions over central simples with b = 0. The [Verlinde formula](../../CatLib/FusionCategory/NearIntegral/Spectrum/Moment.lean) for the multiplicity f of z* in z ⊗ z, after subtracting the orthogonality sum, has terms E³/d − Ed. The ±1 terms vanish. The two other sets are paired by the Galois permutation. [Summing](../../CatLib/FusionCategory/NearIntegral/Spectrum/Mass.lean) gives Nf = m²P.
4. The [forgetful functor](../../CatLib/FusionCategory/NearIntegral/Spectrum/Lifts.lean) is fully faithful on these lifts. Indeed the only one meeting the induced unit is the unit, by uniqueness of the pivotal character line. Therefore P is the sum over a nonempty subset of the ordinary simples. Coprimality gives N ∣ P, forcing P = N. Every ordinary simple then commutes with every object by its half-braiding.

### Twist moments in arbitrary rank

The [two quadratic rows](../../CatLib/FusionCategory/NearIntegral/Spectrum/TwistMoment.lean) give separate twist sums. Put J = 2b − ma and R = x − σ(x), so R² = NΔ. For l = 1 or 2 let v be the l-th indicator on simples and H = ∑ dⱼ v(j) over the ordinary simples of dimensions dⱼ. Then

```
∑ᵢ θᵢˡ aᵢ² = 2N H,
∑ᵢ θᵢˡ Jᵢ² = (4v(ρ) − 2m H) R,     ∑ᵢ Jᵢ² = 2NΔ.
```

For l = 1 the pair (H, v(ρ)) is (1, 0). The Galois permutation preserves a and acts on twists by σ². Applying σ² to the ordinary induction sum exchanges the two dimension rows wherever a is nonzero. Adding the sums gives the first identity. The indicator of ρ then gives the second by expanding the square. These identities require no arithmetic restrictions on N or m.

### Conductor restrictions

Write Q = κ² + 4N = d s² with d squarefree, and let c equal d if d ≡ 1 mod 4 and 4d otherwise. The [conductor estimate](../../CatLib/FusionCategory/NearIntegral/Spectrum/Conductor.lean) gives

```
m² c ≤ Q,
|2ν₂(ρ) − m H|² a ≤ Q   for every odd divisor a of d.
```

Here H is the ordinary sum for the second indicator above. In particular **a squarefree Q forces κ = N**. The [general estimate](../../CatLib/Modular/QuadraticMoment.lean) applies to two twist-fixed labels whose normalized row difference is integral after multiplication by a quadratic radical. The [unipotent estimate](../../CatLib/NumberTheory/UnipotentMoment.lean) uses a partial inverse of 2 modulo the odd part of the level, so the second inequality does not require an odd twist level.

For odd N the [ordinary indicator sum](../../CatLib/FusionCategory/NearIntegral/Spectrum/OddIndicator.lean) is 1. Indeed the odd-dimensional complement has no nonunit self-dual simple. The second estimate therefore gives (m+2)² a ≤ Q whenever ν₂(ρ) = −1. If an odd divisor a of d violates this inequality then ν₂(ρ) = 1 by self-duality. The same file gives the exact central lift count for squarefree Q with no separate hypothesis on κ.

The [projection bound](../../CatLib/FusionCategory/NearIntegral/Spectrum/Conductor.lean) also controls twist orders. For any divisor e of c prime to k,

```
e ∑_{θᵢᵏ = 1} Jᵢ² ≤ 2Q.
```

If m² c = Q then the unit and z exhaust the bound for e = c. Every other simple whose twist has order prime to c satisfies 2b = ma. For odd c it follows that the ordinary lifts form a [nondegenerate subcategory](../../CatLib/FusionCategory/NearIntegral/Spectrum/LiftSplitting.lean). Indeed a transparent ordinary lift has twist squaring to one, and b = 0 then forces it to be the unit. In particular squarefree Q gives a ribbon splitting of the center into the ordinary lifts and their centralizer, the subcategory generated by z. The Deligne product formulation uses objects in universe one and morphisms in universe zero.

### The full cubic moment

The [exact formula](../../CatLib/FusionCategory/NearIntegral/Spectrum/Exact.lean) holds without arithmetic restrictions. Let z denote the Galois image of the unit and f the multiplicity of z in z ⊗ z. For each simple i of the center use a, b, c as above. Take k = 0 for a = 0 and otherwise set

```
k = N(c−b)² / (a² + Nbc).
2N² f = ∑ᵢ aᵢ² kᵢ.
```

The first quotient is an integer by the integrality of both eigenvalues. To obtain the sum, conjugate the cubic Verlinde formula, rescale it by dim(z)² and add it to the original formula. Each summand factors using N(d + E) = dim(C) a. The term at z is strictly positive.

[Bounds](../../CatLib/FusionCategory/NearIntegral/Spectrum/Cubic.lean) give 1 ≤ f ≤ m². The Galois row is self-dual and meets the induced unit once. The restriction Gram identity at (z,z) has left side 1 + m². On the right the unit contributes 1 and z contributes f. When κ = N the bound is sharp and every other constituent of the induced unit has zero multiplicity in z ⊗ z.

### A local test for central lifts

For **κ = N**, [`lift_criterion`](../../CatLib/FusionCategory/NearIntegral/Spectrum/LiftTest.lean) detects whether an ordinary simple y admits a half-braiding. It does exactly when no simple in I(y) has trace strictly between 0 and N. Thus the ordinary support of the intermediate columns is precisely the set of ordinary simples without a lift.

Write rᵢ for the multiplicity of y in F(i), and d for its FP dimension. More generally, when f = m², Lean proves the [local moment](../../CatLib/FusionCategory/NearIntegral/Spectrum/LocalMoment.lean) and its [two separate sums](../../CatLib/FusionCategory/NearIntegral/Spectrum/Oriented.lean).

```
∑ rᵢ aᵢ kᵢ = 2m²Nd
∑ rᵢ bᵢ kᵢ = ∑ rᵢ cᵢ kᵢ = m³Nd
```

The restriction Gram identity leaves no contributions to z ⊗ z from the induced unit beyond 1 and z. Verlinde’s formula then shows that the row E²/D − D − fE vanishes on restriction, where D and E are the two dimension rows and the operations are entrywise. Ordinary induction gives the same sum Gd for D and E against the multiplicities rᵢ, with G the global dimension of C. On every contributing column E²/D = (k+2)E − D. Comparing coefficients of 1 and x yields the separate sums.

An ordinary lift of y exhausts the entire sum weighted by c. Conversely, in the absence of such a lift, some positive term in that sum must have b and c both positive. Its trace is strictly intermediate. The proof applies in every rank, and f = m² is automatic for κ = N. It leaves open whether those intermediate columns can occur in a category with noncommutative fusion rules.

### A test using the tensor square

Write H = dim End(z ⊗ z), M = m²N and P for the sum of squared dimensions of ordinary central lifts. The [four-point Verlinde formula](../../CatLib/Modular/ProductNorm.lean) computes the endomorphism dimension of a tensor product of two simples. Applying it to z twice and adding its conjugate gives the [fourth moment](../../CatLib/FusionCategory/NearIntegral/Spectrum/Fourth.lean).

```
2N² (H − 1) = ∑ᵢ aᵢ² kᵢ (kᵢ + 2).
H ≤ 1 + (M + 2) f.
```

[Equality](../../CatLib/FusionCategory/NearIntegral/Spectrum/Envelope.lean) holds precisely when Nf = m²P, or equivalently when no trace lies strictly between 0 and M. For any upper bound t ≤ M on the positive integers k < M satisfying k(k+3)² < M², subtracting (t+2) times the cubic moment gives N(H−1−(t+2)f) ≤ m²(M−t)P.

If a constituent of the induced unit occurs v > 1 times, then v²P ≤ N by the central subring estimate below. Thus v²(H−1−(t+2)f) ≤ m²(M−t). Every intermediate trace satisfies 3k < M, so we can take t = ⌊(M−1)/3⌋. Using f ≤ m² and v² ≥ 4 gives the [commutativity criterion](../../CatLib/FusionCategory/NearIntegral/Spectrum/FourthTest.lean)

```
2(H − 1 − 2f) ≥ m² M  ⟹  the Grothendieck ring is commutative.
```

In particular, for κ = N it suffices that H ≥ 3 + N/2. These bounds do not require any coprimality or squarefreeness assumption.

### Pure exceptional summands of the tensor square

The [signed permutation](../../CatLib/FusionCategory/NearIntegral/Spectrum/SignedRows.lean) π exchanges the unit and z. Its sign εⱼ is negative exactly when aⱼ = 0, meaning that the underlying object consists entirely of copies of ρ. Put nⱼ = [z ⊗ z : j]. The [overlap identity](../../CatLib/FusionCategory/NearIntegral/Spectrum/Overlap.lean) holds in arbitrary rank.

```
∑ⱼ εⱼ nⱼ n_{π(j)} = 0
```

Indeed, multiplying the multiplicity vector by the S-matrix gives the row E²/D. The signed translate gives D²/E. Their pairing reduces to the orthogonality of the unit and z. The unit and z each contribute f on the positive side. Since π preserves the set with aⱼ = 0, the [sum of nⱼ² over that set](../../CatLib/FusionCategory/NearIntegral/Spectrum/PureSquare.lean) is at least 2f. In particular [some pure exceptional constituent occurs](../../CatLib/FusionCategory/NearIntegral/Spectrum/SquareLower.lean), and H ≥ (1 + f)² after including the unit and z.

The [signed inverse](../../CatLib/FusionCategory/NearIntegral/Spectrum/SignedInverse.lean) extends the overlap calculation to all pairs of labels. Put Zᵢⱼ = [z ⊗ i : j] and let P have entry εᵢ at (i,π(i)) and zeros elsewhere. Then Z P Z = P, so P Z P⁻¹ is an integral inverse of Z. For k ≠ π(i) the sum of Zᵢⱼ Z_{π(j),k} over pure j is exactly the sum over nonpure j. In particular, every nonunit constituent k of z² occurs in z ⊗ π(j) for some pure constituent j of z². Take i = z and use the path through the unit on the nonpure side.

### Detecting ordinary lifts by a simple product

In arbitrary rank [tensoring with z](../../CatLib/FusionCategory/NearIntegral/Spectrum/OrdinaryProduct.lean) gives the criterion

    z ⊗ i is simple  ⟺  bᵢ = 0.

The resulting simple products are precisely the j with bⱼ = m aⱼ. For j ≅ z ⊗ i one has aⱼ = aᵢ.

Indeed, for bᵢ = 0 the restriction Gram identity gives Zᵢⱼ = 0 for every pure j, since the two restrictions have disjoint support and z occurs in the induced unit. Sum row i of Z P Z = P across all columns. Every contributing sign is positive, and every row of Z has sum at least one. Thus row i has sum exactly one. The signed inverse also gives the converse description of the image by taking the Galois preimage of j.

For bᵢ > 0 the product contains both a pure and a nonpure summand. The dimension formula gives ∑ⱼ Zᵢⱼ aⱼ = aᵢ + mNbᵢ > 0 and ∑ⱼ Zᵢⱼ cⱼ = −bᵢ < 0, and only pure summands have negative cⱼ.

### A finite test even when Δ has a square factor

[TraceTest](../../CatLib/FusionCategory/NearIntegral/TraceTest.lean) is a second sufficient criterion in any rank. Set M = m²N. Form the finite set T of integers 0 < k < M for which M(M+4)k(k+4) is a square and k(k+3)² < M². Lean proves commutativity if N is coprime to m²∏_{k∈T}(M−k). The kernel checks the examples (N,m) = (16,1), (36,1) and (49,2).

[The pair bound](../../CatLib/FusionCategory/NearIntegral/Spectrum/PairBound.lean) gives the second condition. Both columns have the same a and k, and b,c are distinct and positive. Their contributions to the cubic moment total 2a²k. The strictly positive contribution at z gives a²k < N²m². The trace equation implies kbc < (c−b)². If b < c, this implies c > (k+1)b and hence ma = b+c ≥ k+3. Exchanging b and c gives the same bound in the other order. Thus k(k+3)² < M².

For each extra eigenvalue λ = E/d, [Candidates](../../CatLib/FusionCategory/NearIntegral/Spectrum/Candidates.lean) puts k = λ + λ⁻¹ − 2 in T. Indeed kQ = N(c−b)² and (k+4)Q = Δa². To eliminate the extra terms, multiply the cubic polynomial by

```
∏_{k∈T} (y² − (k+2)y + 1)(M+2−y).
```

Each factor takes the value M−k on both outer roots. The [integral moment](../../CatLib/FusionCategory/NearIntegral/Spectrum/Projection.lean) is a coefficient of a virtual object in the center, so [the filtered sum](../../CatLib/FusionCategory/NearIntegral/Spectrum/Filter.lean) proves N ∣ Pm²∏_{k∈T}(M−k) without arithmetic hypotheses. As before, N ∣ P suffices for all ordinary lifts to exist.

### Every coefficient of the tensor square

Let T again denote the central lifts of ordinary objects and P their total squared dimension. Its centralizer T′ is generated by z. For a central simple j let bⱼ be the multiplicity of ρ in its underlying object and nⱼ its multiplicity in z ⊗ z. Lean checks that Nf = m²P is equivalent to the following [simultaneous formula](../../CatLib/FusionCategory/NearIntegral/Spectrum/SquareCoefficient.lean) for every j.

```
N (nⱼ − δⱼ₁) = m P bⱼ   for j in T′
N (nⱼ − δⱼ₁) = 0        otherwise
```

In particular the formula holds for squarefree Δ. The [dimension-weighted S-matrix sum](../../CatLib/FusionCategory/Dimension/RibbonColumn.lean) over T is supported on T′. Subtract the unit term in Verlinde’s formula and use the [signed Galois permutation](../../CatLib/FusionCategory/NearIntegral/Spectrum/SignedLink.lean) to pair that sum with its conjugate. The difference of the two dimensions at j singles out bⱼ. Evaluating at j = z recovers the cubic equality.

For arbitrary Δ, put R = ∏(M−k) over the bounded intermediate candidates above. [Pairing the filtered square with j](../../CatLib/FusionCategory/NearIntegral/Spectrum/FilteredCoefficient.lean) gives N ∣ mRPbⱼ for every j in T′. The index bound below now gives v² ≤ gcd(N,mRbⱼ) for each repeated vacuum multiplicity v and each such j. A single gcd below four suffices for commutativity. One can omit R in the equality case.

### A bound that also applies when the gcd exceeds one

Let A be a fusion subcategory of the ordinary complement whose simple classes commute with every class of C. For a repeated summand of the induced unit with vacuum multiplicity v, [CentralIndex](../../CatLib/FusionCategory/NearIntegral/CentralIndex.lean) proves v² FPdim(A) ≤ N.

* [Restrict](../../CatLib/FusionCategory/Center/TransferRestriction/Truncate.lean) the transfer basis to A. This preserves the pivotal trace. For a family of v copies of one summand, [restriction of matrix units](../../CatLib/FusionCategory/Center/TransferRestriction/Scalar.lean) kills the off-diagonal units and takes every diagonal unit to the same operator Y with Y² = cY.
* [Projection](../../CatLib/FusionCategory/Center/TransferRestriction/Mask.lean) to the summands i ⊗ 1 ⊗ i* for i in A computes the same restriction. The [first trace comparison](../../CatLib/FusionCategory/Center/TransferRestriction/Index.lean) uses all v copies in the image of Y and gives 1/c ≥ v after conjugating to positive dimensions. The [second projection](../../CatLib/FusionCategory/Center/TransferRestriction/MatrixUnits.lean) uses all v copies again inside one underlying simple of the center. The exceptional induction block is disjoint from it, so only N enters the bound.

The ordinary simples admitting central lifts form such a subcategory. Consequently the [trace bound](../../CatLib/FusionCategory/NearIntegral/TraceBound.lean) gives v² ≤ gcd(N,m²∏_{k∈T}(M−k)). For squarefree Δ one also has v² ≤ gcd(N,m²). Either gcd below four proves commutativity. Lean checks examples with gcd two or three at (N,m) = (12,1), (21,1), (50,1), (30,2) and (24,3). At M = 108, the pair bound eliminates 21 from {3,21}. This reduces the gcd from nine to three at both (108,1) and (27,2), proving commutativity for both choices in every rank.

### Central lifts of the exceptional simple

The [trace and norm of the dimension quotient](../../CatLib/FusionCategory/NearIntegral/Spectrum/Quotient.lean) give aᵢ ∣ N(kᵢ+4) and aᵢ² ∣ N²(kᵢ+4) when aᵢ > 0. When aᵢ = 0, call i pure. Then bᵢ² divides the full discriminant κ² + 4N = NΔ. With cᵢ = maᵢ − bᵢ, the [mixed sum](../../CatLib/FusionCategory/NearIntegral/Spectrum/ExceptionalLifts.lean) ∑ᵢ bᵢcᵢ equals −2N. Its negative terms give ∑_{i pure} bᵢ² ≥ 2N.

Fix any pure i and any constituent B of the induced unit of multiplicity v. The [product calculation](../../CatLib/FusionCategory/NearIntegral/Spectrum/PureProducts.lean) gives

    ∑ⱼ [i ⊗ B : j] cⱼ = −bᵢa_B < 0.

Consequently some pure j occurs. Adjunction gives v ≤ v [i ⊗ B : j] ≤ bᵢbⱼ. If every pure object has bᵢ = 1 then the induced unit is multiplicity-free, proving Proposition 4.4. In particular, when κ² + 4N is squarefree this proves commutativity and supplies at least 2N inequivalent half-braidings on ρ. No coprimality assumption on m is needed.

For arbitrary discriminant put U = ∑_{i pure} bᵢ². The [exact balance](../../CatLib/FusionCategory/NearIntegral/Spectrum/PureBalance.lean) is

    4U + ∑ᵢ kᵢ bᵢ cᵢ = 2N(Δ − f).

Indeed, ∑ᵢ aᵢ² = 2N² by the ordinary restriction formula. Summing the trace equation over the nonpure objects and substituting the cubic moment and mixed sum gives the identity. Every summand kᵢ bᵢ cᵢ is nonnegative, with positive contributions exactly at intermediate traces. Hence 2U ≤ N(Δ − f), with equality precisely when Nf = m²P, in particular for squarefree Δ.

If the full discriminant is squarefree, U counts the inequivalent central lifts of ρ. In this case 2U + m²P = κ² + 4N. The conductor bound forces κ = N here, so there are exactly N(N+3)/2 lifts.

### Positivity and the multiplicity deficit

Write Zᵢⱼ = [z ⊗ i : j], f = Zzz and nᵢ = Zzi. The shifted matrix
I + Z is [positive semidefinite](../../CatLib/FusionCategory/NearIntegral/Spectrum/PositiveShift.lean).
Its eigenvalues are zero on pure columns and strictly positive elsewhere
because the real ratio E/d satisfies E/d + d/E = k + 2 ≥ 2. Testing the
form on the difference of the z and unit vectors gives, for i distinct
from both,

    nᵢ² ≤ f (1 + Zᵢᵢ).

At equality the [entire row](../../CatLib/Modular/PositiveFusion.lean)
satisfies f (Zᵢⱼ + δᵢⱼ) = nᵢ (nⱼ − δ₁ⱼ). Comparing dimensions then forces
i to be pure and f bᵢ = m nᵢ.

For pure i the [restriction Gram identity](../../CatLib/FusionCategory/NearIntegral/Spectrum/PureDefect.lean)
gives nᵢ² ≤ f bᵢ². Equality forces f = m² and nᵢ = m bᵢ. For any vacuum
constituent other than the unit and z, of multiplicity v, there must
then be a pure j with

    m v ≤ bᵢ (m bⱼ − nⱼ).

Thus when κ = N it suffices for one lift of ρ to occur in z² and for
every pure label to have bⱼ − nⱼ ≤ 1. This criterion allows pure
labels with more than one copy of ρ.

### Bounding all repeated vacuum constituents at once

The [multiplicity bound](../../CatLib/FusionCategory/NearIntegral/Spectrum/PureTail.lean) applies in every rank and for all m. For any pure i put Rᵢⱼ = bᵢ bⱼ − Zᵢⱼ − δᵢⱼ. This counts the contribution of all vacuum constituents other than the unit and z to the restriction inner product. Write vₗ for the vacuum multiplicity of l. If the ring is noncommutative, then for every integer t ≥ 2,

    ∑_{l : vₗ ≥ t} vₗ (2 bᵢ vₗ + 1) ≤ ∑_{j pure : Rᵢⱼ ≥ t} Rᵢⱼ bⱼ.

Indeed a repeated l has ordinary mass aₗ ≥ 2vₗ. In i ⊗ l the total exceptional multiplicity on pure summands is at least bᵢ aₗ. Equality would force every nonpure summand j to satisfy bⱼ = m aⱼ, hence to be z times an ordinary lift. But both factors contain ρ after restriction, so the product contains every ordinary simple. Tensoring an ordinary lift with z leaves its ordinary part unchanged. Equality would therefore supply all ordinary lifts and give commutativity. This proves the extra 1 in the bound. A term with vₗ ≥ t can contribute only at an entry Rᵢⱼ ≥ t.

For t = 2 the right side must be at least 8 bᵢ + 2. In particular **the ring is commutative if the sum of bⱼ² over pure j with bⱼ ≥ 2 is at most nine**. If a lift i of ρ exists, use its row. Otherwise use any pure row and subtract at least bᵢ from the diagonal contribution.

### A cubic bound from the missing ordinary dimension

Let D be the sum of bⱼ² over pure j with bⱼ ≥ 2. Put M = m²N.
The [cubic criterion](../../CatLib/FusionCategory/NearIntegral/Spectrum/MissingMass.lean) proves Proposition 4.4 whenever

    N (D − 3)³ ≤ 27 (κ² + 4N).

Here is the estimate behind the criterion. Suppose a vacuum constituent l has multiplicity v ≥ 2. The ordinary simples without a lift have total squared dimension at least (1 − 1/v²)N by the central index bound. In i ⊗ l with i pure, each such simple y occurs at least bᵢ bₗ dᵧ times on restriction, from the copies of ρ ⊗ ρ alone.

Choose 0 ≤ t < M bounding every positive k < M with k(k+3)² < M². Every j containing such a y has bⱼ and cⱼ positive, since otherwise y would lift. Its trace k is at most t, and the trace equation gives

    (M − t) aⱼ ≤ N(t + 4)m cⱼ.

Summing these inequalities and using bₗ ≥ mv strengthens the bound on each pure row to

    (t + 4) ∑_{j pure : Rᵢⱼ ≥ 2} Rᵢⱼ bⱼ ≥ bᵢ (2(t + 4)v² + (M − t)(v² − 1)).

Use a lift of ρ for i if one exists, otherwise any pure i. The sum on the left before scaling is at most bᵢ D. Consequently (D − 5)(t + 4) ≥ 3(M + 4). Taking t maximal among the candidates including zero, we have (t + 2)³ < (M + 4)². Together with D ≥ 10 this forces (D − 3)³ > 27(M + 4), as required.

### Allowing common prime divisors of m and N

[The shared-prime criterion](../../CatLib/FusionCategory/NearIntegral/Spectrum/SharedPrimes.lean)
gives commutativity if both Δ = m²N + 4 and gcd(4N,m²) are squarefree.
The first condition forces m odd. The second then says that each prime
dividing m and N occurs only once in N. The gcd need not be small.

Write P for the squared dimension of the ordinary lifts, Z for the fusion
matrix of z, nⱼ = Zzⱼ and f = n_z. The following argument applies whenever
Nf = m²P, in particular for squarefree Δ. On the subcategory generated by
z, [the square of the matrix](../../CatLib/FusionCategory/NearIntegral/Spectrum/SquareMatrix.lean)
satisfies

    N (Z² − I)ᵢⱼ = m P (aᵢ bⱼ + bᵢ aⱼ + m N bᵢ bⱼ).

Thus Z preserves the norm of a vector supported there whose exceptional
multiplicity is zero. In particular, for i distinct from z, the vector
m eᵢ − bᵢ e_z gives the [row identity](../../CatLib/FusionCategory/NearIntegral/Spectrum/RowNorm.lean)

    ∑_{j ≠ 1} (m Zᵢⱼ − bᵢ nⱼ)² = m².

Let S be the sum of nⱼ² over pure labels. The [lower estimate](../../CatLib/FusionCategory/NearIntegral/Spectrum/PureEstimate.lean)
is 2S ≥ f(m²N + 3 − fP). Indeed m nⱼ = f bⱼ for every nonunit
constituent of z². On its nonpure constituents either 2bⱼ = m aⱼ or
bⱼ = m aⱼ. The latter are Galois partners of ordinary lifts, whose
squared dimensions sum to P.

Suppose a vacuum constituent repeats. Then 4P ≤ N and 4f ≤ m².
For pure j we know bⱼ² divides NΔ. Squarefreeness of Δ gives bⱼ ∣ N,
so bⱼ² divides 4N. The gcd hypothesis gives coprimality with m, and
Nf = m²P gives bⱼ² ∣ 4P. In particular bⱼ² ≤ N.

Choose a pure i in z². For every pure j in z², the integer
m Zᵢⱼ − bᵢ nⱼ cannot vanish, since otherwise m² would divide
f bᵢ bⱼ and hence f. The row identity now bounds the number of
such labels by m². Since m nⱼ = f bⱼ, this gives
[S ≤ f²N](../../CatLib/FusionCategory/NearIntegral/Spectrum/RowObstruction.lean),
contradicting the lower estimate.

### An involution on central simples

Continue to assume Nf = m²P and work in the subcategory generated by z.
Subtract the unit contribution from the z row by setting gⱼ = nⱼ − δ₁ⱼ.
The [corrected matrix](../../CatLib/FusionCategory/NearIntegral/Spectrum/Orthogonal.lean)

    Rᵢⱼ = m Zᵢⱼ − bᵢ gⱼ

is symmetric and satisfies RRᵀ = m²I. Whenever m divides bᵢ, row i
therefore has just one nonzero entry. Write j for its position. The
[dimension and twist identities](../../CatLib/FusionCategory/NearIntegral/Spectrum/RowTwist.lean)
determine its sign and give θⱼ = θᵢ. The [reverse row](../../CatLib/FusionCategory/NearIntegral/Spectrum/RowInvolution.lean)
returns i. The [restriction formula](../../CatLib/FusionCategory/NearIntegral/Spectrum/RowRestriction.lean)
gives the same multiplicity for **each** ordinary simple in i and j.
Indeed, for any ordinary y with dimension dᵧ and multiplicity vector cᵧ,
one has Zcᵧ = cᵧ + m dᵧ b and hence Rcᵧ = m cᵧ.

* For nonpure i the entry is m and bⱼ = maᵢ − bᵢ. This applies to
  **every nonpure i** for squarefree Δ. In the middle case 2bᵢ = maᵢ,
  oddness of m gives the required divisibility.
* For pure i with m dividing bᵢ the entry is −m and bⱼ = bᵢ.

### A nonunit ordinary simple with a half-braiding

For odd N > 1 and squarefree Δ, [a nonunit ordinary simple admits a
central lift](../../CatLib/FusionCategory/NearIntegral/Spectrum/TwistDivisor.lean).
There is no condition on gcd(N,m).

First, for odd N alone, subtract the first twist moment from the second.
The ordinary indicator sum is one, so

    ∑ᵢ (θᵢ² − θᵢ) Jᵢ² = 4 ν₂(ρ) (x − σ(x)).

If a nonzero integer d divides Jᵢ² for every i with θᵢ ≠ 1, then
**d² divides 16NΔ**. Indeed the sum divided by d is an algebraic
integer, and its square is rational since ν₂(ρ)² = 1.

Now take Δ squarefree. The [denominator estimate](../../CatLib/FusionCategory/NearIntegral/Spectrum/PureDenominator.lean)
gives bᵢ² ∣ N for each pure label. For a pure constituent i of z² it gives

    N ∣ P² bᵢ²    or    bᵢ² S ≤ P² m².

To see this, take any pure constituent j and write t = N/(bᵢ bⱼ).
This is integral. If t divides P then N divides P² bᵢ². Otherwise
t Zᵢⱼ − P is a nonzero integer. Using N nⱼ = m P bⱼ gives
bᵢ² nⱼ² ≤ P² (m Zᵢⱼ − bᵢ nⱼ)². Summing proves the alternative.
When 3P ≤ N and 3P ≤ m² the lower estimate for S forces divisibility.

Suppose only the unit lifts. Then P = 1, m² = Nf ≥ N ≥ 3, and the
centralizer of the lifts is the entire center. Every pure simple occurs
in z², so bᵢ² = N for every pure i. The only nonpure labels with Jᵢ ≠ 0
are the unit and z, by the row involution. Both have twist one.
We may therefore take d = 4N, giving N ∣ Δ and hence N ∣ 4, impossible.

### Nondegenerate ordinary lifts

Assume N odd and Δ squarefree. If the ordinary lifts form a
nondegenerate braided fusion subcategory T, **every ordinary simple
admits a central lift**. Thus [Proposition 4.4 holds under these
hypotheses](../../CatLib/FusionCategory/NearIntegral/Spectrum/MugerIndex.lean)
in any rank. Neither m nor N needs to be squarefree.

Here is how the proof uses the centralizer H of T.

1. [Müger decomposition](../../CatLib/Modular/MugerMoments.lean)
   writes every central simple as a unique product of one simple from
   T and one from H. The twists multiply. For the multiplicities a, b
   and J, the effect of the T factor is multiplication by its dimension.
   Thus [factoring the ordinary square sum](../../CatLib/FusionCategory/NearIntegral/Spectrum/MugerMass.lean)
   gives P ∣ 2N².
2. For a pure i in H the [formal codegree in H](../../CatLib/FusionCategory/NearIntegral/Spectrum/MugerDivisor.lean)
   is NΔ/(P bᵢ²). It is integral. Since bᵢ² ∣ N and Δ is coprime to 2N,
   we get P bᵢ² ∣ N. A pure summand of z² exists, so the index d = N/P
   is integral. Also df = m².
3. If d > 1 then d ≥ 3. Repeat the denominator estimate with d in
   place of N and 1 in place of P. Every pure j in H satisfies bⱼ² ∣ d.
   Since S > m², one gets d ∣ bᵢ² for every pure i in H. Hence
   d ∣ Jᵢ² throughout H, using d ∣ m² for the nonpure labels.
4. The second twist moment factors as the second Gauss sum of T times
   the corresponding moment on H. The [squared modulus of the Gauss
   sum](../../CatLib/Modular/SecondGaussNorm.lean) is P times an algebraic
   integer. Dividing the H moment by d still gives an algebraic integer.
   Taking squared moduli in the twist identity now gives

       d ∣ (4ν₂(ρ) − 2m)² Δ.

   Since d divides m² and ν₂(ρ) = ±1, multiplying by (4ν₂(ρ) + 2m)²
   gives d ∣ 2¹⁰. This contradicts oddness and d > 1.

### Odd exceptional multiplicity

For irrational global dimension, **odd κ forces κ = N** and
ν₂(ρ) = 1 for every spherical pivot. There is no squarefreeness hypothesis
in this [parameter calculation](../../CatLib/FusionCategory/NearIntegral/Spectrum/OddExponent.lean).

Indeed, write κ = mN and G for the spherical global dimension. The norm
G σ(G) = N²(m²N + 4) is odd. Every prime in the Frobenius–Schur exponent
divides this norm by the [categorical Cauchy theorem](../../CatLib/FusionCategory/Dimension/PrimeExponent.lean).
Thus a single Galois automorphism squares every twist. The first twist
moment of J² is −2m(x − σ(x)), whose square is rational. Its square
therefore equals the square of the second moment, giving

    (4ν₂(ρ) − 2m)² = 4m².

Self-duality gives ν₂(ρ) = ±1, so positivity of m forces the claim.

In particular, **odd N and squarefree Δ suffice for Proposition 4.4 in
every rank**. Squarefreeness excludes even m, so κ is odd and m = 1.
Then f = 1 and Nf = m²P imply P = N. Thus
[every ordinary simple lifts](../../CatLib/FusionCategory/NearIntegral/Spectrum/OddLifts.lean).
This argument needs no nondegeneracy hypothesis on the ordinary lifts.

### Self-dual central simples at odd κ

In any complex modular category of odd twist level, a simple object has
[tensor square](../../CatLib/Modular/GaloisSquareIndicator.lean) equal to
the multiplicity-free sum of all self-dual simples. Their second indicators
are +1. The proof combines the cubic modular relation and Verlinde formula
with the automorphism squaring all twists in Bantay's indicator formula.

In irrational global dimension with odd κ, this simple can be taken to be
[the Galois label z](../../CatLib/FusionCategory/NearIntegral/Spectrum/OddSquare.lean).
Let Y consist of the self-dual central simples, and let X consist of the
members of Y restricting entirely to copies of ρ. The signed permutation
preserves Y. Its signs on the square of z give
[the two equalities](../../CatLib/FusionCategory/NearIntegral/Spectrum/SelfDualMass.lean)

    |Y| = 2|X|,       2 ∑_{i in X} bᵢ = N + 3.

Each bᵢ in this sum is odd. [All ordinary simples lift](../../CatLib/FusionCategory/NearIntegral/Spectrum/SelfDualLifts.lean)
exactly when |Y| = N + 3, equivalently when every i in X restricts to a
single copy of ρ. For commutativity alone the fourth moment gives the
weaker sufficient condition 2|Y| ≥ N + 6. This still leaves the general
implication in Proposition 4.4 open.

### An arithmetic test for nondegeneracy

Assume again N odd and Δ squarefree. Write N = t s² with t squarefree.
The [square-part criterion](../../CatLib/FusionCategory/NearIntegral/Spectrum/LiftConductor.lean)
proves that every ordinary simple lifts, and hence proves Proposition 4.4,
whenever **s² < 3m²**. In particular this allows N = t m² for any
squarefree t, with no restriction on the exponents of primes in m.

For a set of ordinary lifts whose twists have order dividing l, add their
Galois partners. These two sets are disjoint and give equal contributions
to the sum of J². Thus for every divisor e of the quadratic conductor
coprime to l, the sum of the squared dimensions of the original set is
at most NΔ/(e m²).

Here tΔ is squarefree and odd. Take e = tΔ and l = 2. A nonunit
transparent ordinary lift would give three distinct labels of twist
squaring to one, namely the unit, that lift and its dual. Distinctness
follows from full faithfulness on ordinary lifts and the vanishing
second indicator of every nonunit ordinary simple. Their squared
dimensions sum to at least three, contradicting the bound s²/m².
Thus the nondegeneracy argument applies.

## The Tannakian case

* **Proposition 4.11.** Assume the braiding is nonsymmetric, D is Tannakian and the global FP dimension is integral. Then D is the Müger center and the whole category is integral. The [balancing argument](../../CatLib/FusionCategory/NearIntegral/Balancing.lean) gives Sρρ = −N and N(θρ + θρ⁻¹) = −κ dim(ρ). The [integer trace argument](../../CatLib/FusionCategory/NearIntegral/Integral.lean) gives all three possibilities.

| Exceptional twist | Multiplicity constraint | Global FP dimension |
| --- | --- | --- |
| θρ² = −1 | κ = 0 | 2N |
| Primitive cube root | N = 2κ² | 3N |
| −1 | 4N = 3κ² | 4N |

## The non-Tannakian case

* **Proposition 4.12.** The [sign argument](../../CatLib/FusionCategory/NearIntegral/Signs.lean) proves that the complementary subcategory D is always symmetric. It is Tannakian exactly when it lies in the Müger center. Otherwise κ = 0, the global FP dimension is 2N and the [exceptional twist](../../CatLib/FusionCategory/NearIntegral/Twists.lean) satisfies θρ¹⁶ = 1 for every ribbon structure.
* The [self-crossing identity](../../CatLib/Modular/SelfCrossing.lean) expresses θρ² dim(ρ) as a weighted sum of ordinary traces. Here each summand is a Gaussian integer since the normalized crossing squares to a sign on every nonzero channel. Squaring the sum and dividing by N puts θρ⁴ in ℚ(i). [Torsion in that field](../../CatLib/NumberTheory/GaussianTorsion.lean) has order dividing four.

## Group representations

* **Proposition 4.13.** Write N = FPdim(D) as in §3.1. When the categorical dimension is 3N, the [group theorem](../../CatLib/FusionCategory/NearIntegral/Group.lean) gives a linear tensor equivalence with Rep(G) for a group of order 3N. The equivalence need not preserve the given braiding.
* The proof also works for any odd square-free FP index. A nontransparent ordinary simple would force κ = 0 and index two. Hence D is transparent and Tannakian. The [index argument](../../CatLib/FusionCategory/OddSquarefree/Index.lean) applies the odd square-free theorem to the de-equivariantization and pulls its symmetry back along the faithful free module functor. Deligne’s theorem then supplies the group.

## Remaining scope

**Proposition 4.4 remains open here for arbitrary nonpointed complements.** Any remaining counterexample has rank at least nine and must have trace bound at least four. For odd N the ambient rank must be at least fourteen. In [equations (21)–(25)](https://arxiv.org/pdf/2407.15955#page=18), the unweighted sum of N/fφ is at most N. The sum weighted by the representation dimensions already equals N by (21). Its equality to N cannot by itself force each dimension to equal one. The earlier pointed argument uses pointedness both to compute the induction multiplicity and to evaluate the character on the ordinary part of F I(1).

The case tables of Section 5 are outside the selected targets.
