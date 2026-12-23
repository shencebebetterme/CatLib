# Norm, trace, and formal codegrees of fusion categories

Andrew Schopieray, [arXiv:2005.13760v1](https://arxiv.org/abs/2005.13760v1). [Reader](Main.lean) · [Axiom checks](../../Tests/SchopierayFormalCodegrees.lean).

The results concern complex fusion categories. The absolute norm is the absolute constant coefficient of the monic minimal polynomial. The degree is taken over the rationals. The reader follows the numbering of the first arXiv version.

## Checked statements

| Source | Lean result and scope |
| --- | --- |
| Theorem 3.1, Propositions 3.2–3.3 | [Finiteness](../../CatLib/FusionCategory/Codegree/Finiteness.lean) proves that every family with bounded norm has finitely many tensor equivalence classes. A bounded positive absolute coefficient also suffices, even when its index varies. [Rank](../../CatLib/FusionCategory/Codegree/Rank.lean) proves rank raised to degree is at most the norm. |
| Proposition 4.2 and Corollary 4.3 | [ReciprocalTrace](../../CatLib/NumberTheory/ReciprocalTrace.lean) characterizes divisibility and proves integrality of reciprocal moments under prime multiplicity bounds. |
| Theorem 4.4 and Corollary 4.6 | [Formal](../../CatLib/FusionCategory/Codegree/Formal.lean) derives Galois conjugacy of every formal codegree, rank equal to degree and commutativity. The starting representation can have arbitrary finite dimension. Noncommutativity therefore excludes an indivisible codegree. |
| Proposition 4.11 and Corollary 4.12 | The prime multiplicity estimate for degree greater than one yields the degree bound for square-free norm. The estimate uses a [central idempotent argument](../../CatLib/FusionRing/Codegree/Orbit.lean) requiring no spherical structure. The norm-one codegree of the trivial category has no prime divisor and must be excluded from the existence assertion. |
| Theorem 4.13 | [Squarefree](../../CatLib/FusionCategory/Codegree/Squarefree.lean) gives an integer or one of the two numbers $(5\pm\sqrt5)/2$. In the latter case the rank is two and the nonunit satisfies $X^2=1+X$. With small morphism spaces [the pivotal equivalence](../../CatLib/FusionCategory/Codegree/Fibonacci.lean) identifies the category with Fibonacci or its conjugate. |
| Lemma 5.1, Propositions 5.2 and 5.4, Corollary 5.3 | For spherical dimension $p$ prime, [PrimeCodegrees](../../CatLib/FusionCategory/Codegree/PrimeCodegrees.lean) proves the field and degree bounds for every irreducible representation. [PrimeUnits](../../CatLib/FusionCategory/Codegree/PrimeUnits.lean) constructs the units and proves (34) with the representation dimensions as weights. |
| Theorem 5.5 | [SafePrime](../../CatLib/FusionCategory/Codegree/SafePrime.lean) proves pointedness or $p=5$ for spherical categories of norm $p=2q+1$ with both primes. No braiding is required. |
| Proposition 5.11 | [Prime](../../CatLib/FusionCategory/Codegree/Prime.lean) proves pointedness in prime global dimension other than five for braided categories equipped with a ribbon structure. |
| Theorem 5.12 | [PrimeNorm](../../CatLib/FusionCategory/Codegree/PrimeNorm.lean) gives pointedness, the Fibonacci rule with one of the two irrational global dimensions, or the Fibonacci product based ring at global dimension five. [PrimeClassification](../../CatLib/FusionCategory/Codegree/PrimeClassification.lean) lifts this to spherical tensor equivalence for objects in universe one and morphisms in universe zero. |

## Proofs of the prime cases

For an irreducible formal codegree $f$, the quotient $p/f$ is the dimension of the restriction of a simple central object. If no integer greater than one divides $f$, Theorem 4.4 makes $f$ conjugate to $p$ and hence equal to it. Otherwise any such divisor also divides $p$. This proves that $f/p$ and its inverse are integral. The unit can be taken in the ring of integers of $ℚ(f)$.

The conjugates of $f$ give distinct conjugates of the pivotal character on the object realizing $p/f$. The joint character bound gives degree strictly less than $p$ when the Perron dimension differs from $p$. In the pointed case all codegrees are rational. [Cyclotomic descent](../../CatLib/NumberTheory/PrimeCyclotomicDescent.lean) takes the compositum with the field of $p$-th roots of unity. Its relative degree is a power of $p$ smaller than $p$, hence one. Reality gives the degree divisor $(p-1)/2$ for odd $p$.

For (34), [TransferSupport](../../CatLib/FusionCategory/Center/TransferSupport.lean) uses the vector spaces of maps from the distinct simple summands of the induced unit into that unit. Each is irreducible and every irreducible is represented exactly once. The trace of the identity gives the sum of the inverse units weighted by the dimensions of those spaces.

For Theorem 5.5, let $d$ be the degree of the global Frobenius–Perron dimension. When that dimension differs from $p$, [SphericalBound](../../CatLib/FusionCategory/Codegree/SphericalBound.lean) constructs two disjoint families of $d$ characters. A [partial character bound](../../CatLib/FusionCategory/Codegree/CharacterBound.lean) and the [trace gap](../../CatLib/NumberTheory/TraceGap.lean) give $26d<11p$. The categorical Cauchy theorem puts the simple dimensions in a prime-power cyclotomic field. Reality and the strict bound imply $d$ divides $(p-1)/2$. This proof only needs the degree estimate for the Perron character.

For Proposition 5.11, a nontrivial Müger center already accounts for the full rank. In the modular case the [normalized twist orbits](../../CatLib/Modular/PrimeDimension/Shift.lean) leave an exceptional possibility at five. In the [fixed vacuum case](../../CatLib/Modular/PrimeDimension/Fixed.lean), finite Fourier inversion shows that the vacuum is the only simple with twist one. Galois invariance then forces integer simple dimensions.

At five, the two exceptional squared dimensions have sum three and product one. The [sum of formal codegrees](../../CatLib/Modular/TableNorm.lean) is therefore 25. [NormTwentyFive](../../CatLib/Classification/RankFour/NormTwentyFive.lean) proves by the rank-four associativity equations and kernel-checked finite enumeration that this determines the based ring up to relabeling.

## Identifying Fibonacci

For Theorem 4.13, the [pentagon equations](../../CatLib/FusionCategory/Fibonacci/Equations.lean) force the normalized recoupling parameter to satisfy $a^2+a=1$. [The two tensor forms](../../CatLib/FusionCategory/Fibonacci/TensorForm.lean) are exchanged by a field automorphism that negates $\sqrt5$. [Tensor recognition](../../CatLib/FusionCategory/FusionChannels/TensorRecognition.lean) compares the associators using these coefficients. It also proves uniqueness of a pivot whenever every simple occurs in its own square. Thus the equivalence respects the specified pivot, including when the input has no chosen braiding. The [target](../../CatLib/Models/Fibonacci/Recognition.lean) has the pivot of the standard ribbon structure, with the scalar action conjugated in the second case. This part assumes morphisms in universe zero.

## The dimension-five product

The two rank-two subcategories give an [exact factorization](../../CatLib/FusionCategory/Fibonacci/Factors.lean). The [intrinsic dimension of an exact factorization](../../CatLib/FusionCategory/Dimension/Factorization.lean) is multiplicative. The possible factor dimensions are $(5+\sqrt5)/2$ and $(5-\sqrt5)/2$. Since their product is five, [both forms occur](../../CatLib/FusionCategory/Fibonacci/Mixed.lean).

Using the Deligne product construction of paper 6, [multiplication with specified factor models](../../CatLib/FusionCategory/Deligne/FactorEquivalence.lean) gives an equivalence from the [mixed Fibonacci product](../../CatLib/Models/Fibonacci/MixedProduct.lean). Every simple occurs in its own square, so the [pivot on the product](../../CatLib/FusionCategory/Deligne/FactorPivot.lean) is unique and spherical. Theorem `prime_spherical_sum` starts with the given spherical pivot and the norm of the sum of squared dimensions. The conclusion concerns spherical tensor equivalence. It imposes no compatibility with the source braiding.

## Remaining scope

The conjectures in Section 6 are outside the theorem targets.

Run `lake build papers.P20200528_Schopieray_FormalCodegrees.Main` and `lake env lean -DautoImplicit=false Tests/SchopierayFormalCodegrees.lean`.
