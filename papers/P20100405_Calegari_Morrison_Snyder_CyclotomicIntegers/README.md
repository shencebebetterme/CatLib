# Cyclotomic integers, fusion categories, and subfactors

Frank Calegari, Kim Morrison and Noah Snyder · [arXiv:1004.0665v2](https://arxiv.org/abs/1004.0665v2) · [Paper](https://arxiv.org/pdf/1004.0665v2) · [Lean reader](Main.lean) · [Axiom checks](../../Tests/CyclotomicIntegers.lean)

## Graphs with a growing tail

[Theorem 1.0.6](https://arxiv.org/pdf/1004.0665v2#page=2) is checked **without an effective cutoff** in [RootedGraph.abelian_alternative](../../CatLib/LinearAlgebra/RootedGraph/Abelian.lean). The input is a finite connected loopless undirected multigraph with a distinguished vertex. The parameter counts added edges, so the number of vertices is the size of the base graph plus this parameter. For all sufficiently long tails the graph has one of two properties.

* It is a path or a D diagram and every eigenvalue is a root of unity plus its inverse. [IsAD](../../CatLib/LinearAlgebra/RootedGraph/Leaf.lean) records the shape by peeling the tip until one vertex or a fork with two terminal leaves remains.
* Its spectral radius exceeds two and the square of the radius generates a nonabelian extension of the rationals.

The proof works uniformly in the matrix size. [A rank bound](../../CatLib/LinearAlgebra/SpectralOutliers.lean) controls the number of distinct eigenvalues outside a symmetric interval by twice the number of exceptional rows. [Cyclotomic finiteness](../../CatLib/NumberTheory/CyclotomicOutliers/Finiteness.lean) applies even when the exceptional conjugates approach the boundary. Together they give [finitely many possible large cyclotomic squares](../../CatLib/LinearAlgebra/CyclotomicSpectrum.lean). [Strict growth](../../CatLib/LinearAlgebra/RootedGraph/Extension.lean) then bounds the exceptional tail lengths. [Six extra edges](../../CatLib/LinearAlgebra/RootedGraph/Dynkin.lean) suffice for the separate assertion that a base outside the rooted A and D shapes has grown past radius two.

For [Theorem 1.0.3](https://arxiv.org/pdf/1004.0665v2#page=1), [graph_exclusion](../../CatLib/FusionCategory/Dimension/GraphIndex.lean) rules out realization of the index as the FP dimension of **any** object of a fusion category over an algebraically closed field of characteristic zero, with field and homs in universe zero. Applying this to finite-depth subfactors requires the external construction of the even part and the identification of the dimension of its canonical object with the index.

## Small dimensions

* [house_cos](../../CatLib/NumberTheory/SmallHouse/Maximum.lean) identifies every cyclotomic house strictly below two as twice the cosine of π divided by an integer at least two. The house is the maximum modulus over all conjugates. [fp_cos](../../CatLib/FusionCategory/Dimension/GraphIndex.lean) applies this to arbitrary objects and includes the endpoint two separately.
* [Lemma 5.1.1](../../CatLib/NumberTheory/SmallHouse/Trace.lean) holds through the closed endpoint 76/33. For a cyclotomic integer with house at most this bound and squared modulus different from 4 and 5, the mean squared modulus is strictly below 23/6. Four rational tangents and three linear factors give the certificate. The lemma also covers nonreal cyclotomic integers.
* [Theorems 1.0.1 and 1.0.5](../../CatLib/NumberTheory/SmallHouse/DegreeThree.lean) are checked above two **when the square has degree at most three**. The list consists of (√7 + √3)/2, √5, 1 + 2 cos(2π/7), √(3 + √5) and (1 + √13)/2. [fp_exceptional](../../CatLib/FusionCategory/Dimension/GraphIndex.lean) specializes it to FP dimensions.

The proof uses Galois symmetry. In [degree two](../../CatLib/NumberTheory/SmallHouse/Quadratic.lean) the norm is a square or becomes one on multiplication by the discriminant. In [degree three](../../CatLib/NumberTheory/SmallHouse/CubicOrbit.lean) a choice of signs lifts the cyclic action on the squares to their square roots. The signed pair sum is integral. Its equation and the square discriminant leave [one cubic](../../CatLib/NumberTheory/SmallHouse/CubicCheck.lean) in a finite search checked by the Lean kernel. [The large root](../../CatLib/NumberTheory/SmallHouse/CubicRoots.lean) gives the seventh-root value even up to √(11/2).

## Unrestricted finiteness

[finite_dimensions](../../CatLib/FusionCategory/Dimension/GraphIndex.lean) gives one finite set for all possible FP dimensions in (2, 76/33] over the fields and categories above. It has no degree hypothesis. The proof applies to [all real cyclotomic integers](../../CatLib/NumberTheory/SmallHouse/Finiteness.lean) with absolute value above two and house at most 76/33.

After separating √5 up to sign, a minimal conductor divides 8 · 9 times the product of the primes from 5 through 71. [Counting unequal coefficients](../../CatLib/NumberTheory/SmallHouse/Sparsity.lean) leaves at most three terms across each prime at least 73. [Fourier inversion](../../CatLib/NumberTheory/SmallHouse/Frequencies.lean) recovers the conjugate pairs even when one translate is missing. [A fourth-degree polynomial](../../CatLib/NumberTheory/SmallHouse/Peak.lean) controls their real projections. This gives [descent](../../CatLib/NumberTheory/SmallHouse/Layer.lean) across those primes and all repeated primes at least five. [Eight and nine translates](../../CatLib/NumberTheory/SmallHouse/PrimePower.lean) bound the exponents of two and three.

The unrestricted higher-degree exclusion, realizations including the appendix, the small-index application in Theorem 1.0.8, and the effective estimates and worked families remain open here.
