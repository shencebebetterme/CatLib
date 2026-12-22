# Higher central charges and Witt groups

Siu-Hung Ng, Eric C. Rowell, Yilong Wang and Qing Zhang. [Paper, v3](https://arxiv.org/abs/2002.03570v3) · [Lean reader](Main.lean) · [Axiom audit](../../Tests/HigherChargeSignatures.lean)

## Signatures and higher charges

[Sections 2–4](https://arxiv.org/pdf/2002.03570v3#page=6) use the positive real square root of the global dimension. The sign records which square root a Galois automorphism selects. Lean uses automorphisms of ℂ and additive notation for the sign group.

- Lemma 2.2 and Theorem 2.3. The normalized fermionic matrix transforms by signed row permutations. Removing Tannakian subgroups of the symmetric center reduces the general pseudounitary braided case to the nondegenerate and slightly degenerate cases. A commuting Galois orbit gives cyclotomicity. Total reality and integrality are separate conclusions.
- Theorems 3.4–3.5. Both categorical and Frobenius–Perron signatures descend to Witt and super-Witt groups. Relative products carry the correction from the dimension of sVec.
- Theorems 4.1 and 4.4. The two higher-charge formulas use the action on the twists, with a chosen cube root of the first charge. The [normalized Galois symmetry](../../CatLib/Modular/LinearGalois.lean) used here is proved in CatLib.
- Propositions 4.6 and 4.8. The [higher charge homomorphism](../../CatLib/FusionCategory/Signature/WittCharge.lean) on pseudounitary Witt classes recovers the ordinary charge and every signature value. This proves the stated kernel description.

### A normalization in Remark 4.7

The [remark](https://arxiv.org/pdf/2002.03570v3#page=16) claims injectivity on all pairs of a root of unity and a sign function. Take the charge and its cube root both equal to −1 and the sign constantly −1. The transform is identically 1, just as for the identity pair. [The Lean counterexample and repair](../../CatLib/FusionCategory/Signature/Transform.lean) show why requiring the sign at the identity to be +1 suffices. Every signature arising from a category satisfies this condition.

## The odd orthogonal family

[Sections 5–7](https://arxiv.org/pdf/2002.03570v3#page=17) study type B of rank r at level 2r + 1. The [model calculation](../../CatLib/Models/WZW/OddOrthogonal/Signature.lean) proves the Perron dimension formula for all WZW models. The [type B enumeration](../../CatLib/Modular/WZW/OddOrthogonal/Product.lean) groups long roots in strings of consecutive integers.

[Theorem 6.6](../../CatLib/Models/WZW/OddOrthogonal/Sequences.lean) holds for every ℓ ≡ 2 modulo 4. The [greedy construction](../../CatLib/Models/WZW/OddOrthogonal/Greedy.lean) starts at 2ℓ+1 and takes the least new rank in that residue class modulo 8ℓ+2 coprime to all previous terms. For r = (8ℓ+2)t + 2ℓ+1, an automorphism of exponent 4ℓ+1+8r on the selected roots of unity fixes every other rank in a prescribed finite set. The [level lattice index](../../CatLib/Models/WZW/OddOrthogonal/LevelIndex.lean) is 4(4r)ʳ. The [sine product for √r](../../CatLib/Models/WZW/OddOrthogonal/SineBlocks.lean) has ℓ negative blocks of length 4t+1 and a positive tail. This fixes √r. The [root products](../../CatLib/Models/WZW/OddOrthogonal/Progression.lean) then give exactly one negative sign.

Thus every relation has even coefficients. [`IsingFamily`](../../CatLib/FusionCategory/Signature/IsingFamily.lean) gives the signature kernel on each nonempty subfamily, including the finite prefixes, independence after super base change in Corollary 6.7 and injectivity of the higher charge map in Corollary 6.8.

For a separate construction that also separates the classes modulo the pointed subgroup, choose r = 18t + 5 recursively with t equal to the product of earlier ranks. These ranks are pairwise coprime. The Chinese remainder theorem gives an exponent congruent to 3 modulo the selected rank and 1 modulo 16 and the other ranks in any finite set. Squaring the automorphism fixes square roots of integers. Its exponent at the selected rank becomes 9 + 8r modulo 16r. The [sine signs](../../CatLib/Modular/WZW/OddOrthogonal/Sines.lean) cancel in pairs except for a final negative factor.

Thus [distinct finite sums](../../CatLib/Models/WZW/OddOrthogonal/Family.lean) remain distinct modulo pointed classes and after super base change modulo the image of the pointed subgroup. This result uses the actual quantum-group categories and needs no conformal embedding.

## Braiding reversal and Theorems 7.2 and 7.3

[Vector reconstruction](../../CatLib/Modular/WZW/OddOrthogonal/Skein.lean) is the first step of the direct proof of (6.23). For rank n ≥ 2 the graph uses Young diagrams whose first two row lengths sum to at most 2n + 1 and whose first column has length at most n. Replacing the first column of height h by one of height 2n + 1 − h separates the two parities. A loop becomes an ordinary box step. The exceptional lift of the longest single row has only one neighbor. At a new endpoint with two predecessors, exchanging the order of two boxes gives a diamond. Their contents separate the paths, so the crossings and vacuum projections span all endomorphisms. The ribbon trace determines the signs on the three channels of the square. The resulting braided equivalence in `VectorData.recognition` allows different orientations with matching loop and skein parameters.

[Equation (6.23)](https://arxiv.org/pdf/2002.03570v3#page=21) comes from a conformal embedding. Lean instead [identifies the centralizer of the fermion](../../CatLib/Models/WZW/OddOrthogonal/Line.lean) with the weights whose last Dynkin coordinate is even. In this sector, tensoring the vector with the transparent fermion and reversing the braiding gives the same skein parameters as the original vector. The reconstruction theorem supplies a braided equivalence with the reverse. Hence the original category and its reverse minimally extend the same sector. The sixteen-class theorem gives [`in_ising_cycle`](../../CatLib/Models/WZW/OddOrthogonal/Double.lean) for **every rank n ≥ 2**. The conformal embedding itself is outside this argument.

[The phase calculation](../../CatLib/Models/WZW/OddOrthogonal/Anomaly.lean) uses the Fourier trace at odd modulus and descent at multiples of four. Averaging over translations in each orthogonal coordinate gives a factor of i or a vanishing sum. The vacuum entry of the modular relation then identifies the [categorical charge](../../CatLib/Models/WZW/OddOrthogonal/CentralCharge.lean) with the conjugate anomaly. Thus `witt_square` gives the precise Ising power (2n + 1)² for the generator with charge exp(πi/8), and `quantum_order` gives order 32. For rank one the short root has squared length one. Writing λ = j e₁ / 2 gives weights j = 0,…,6 and twist exp(πi j(j+2)/16), the SU(2) level-six convention. [The four even weights](../../CatLib/Models/SlTwo/SixGraph.lean) have distinct twists. There is only one new endpoint with two predecessors, and the annular crossing separates its paths. [Reversing the braiding](../../CatLib/Models/SlTwo/SixReverse.lean) exchanges weights 2 and 4. The even sector therefore admits the same doubling argument. The Gauss sum has only two surviving terms, and its normalized square is exp(9πi/8).

[The printed generator](../../CatLib/Models/SlTwo/IsingGenerator.lean) is SU(2) at level two. Its charge is exp(3πi/8). [`equation_623`](../../CatLib/Models/WZW/OddOrthogonal/Square.lean) gives exponent 11 when n is 0 or 3 modulo 4 and exponent 3 otherwise. Both this statement and `order_32` cover every positive rank.

[Theorem 7.2](../../CatLib/Models/WZW/OddOrthogonal/Ising.lean) holds for every odd power of the Ising generator. There are infinitely many square roots distinct modulo the pointed subgroup. The independent countable family in `super_rank` consists of elements of order two in the super-Witt quotient by the pointed image. Both conclusions are unconditional.

[Theorem 7.3](https://arxiv.org/pdf/2002.03570v3#page=32) concerns the actual subgroup sW₂ generated by completely anisotropic s-simple categories of Witt order two. Lean uses the [definition of s-simplicity](https://arxiv.org/pdf/1109.5558#page=17) and proves the following part of the structure theory.

- In an anisotropic slightly degenerate category, distinct s-simple factors centralize each other. The odd line acts freely on simples, so it contributes nothing to the endomorphisms of a tensor product across their intersection. [The decomposition](../../CatLib/FusionCategory/SuperWitt/Simple/Factors.lean) expresses the class as the pointed part plus a sum over the actual s-simple subcategories. Each factor is [intrinsically s-simple](../../CatLib/FusionCategory/SuperWitt/Simple/Intrinsic.lean).
- [Ordinary involutions](../../CatLib/FusionCategory/SuperWitt/Simple/Radical.lean) land in the sum of the pointed image and sW₂. Uniqueness of the ordinary anisotropic representative gives a braided equivalence with its reverse. The symmetric center of its pointed part is characteristic. When it is sVec, restrict to its centralizer. When it is trivial, split off the pointed part and extend the complement by sVec. Braiding reversal permutes the s-simple factors and negates their classes. Opposite classes cancel in pairs.
- Differences of the square roots from Theorem 7.2 are ordinary involutions. Removing the pointed terms leaves [a countable independent family inside sW₂](../../CatLib/Models/WZW/OddOrthogonal/SuperRank.lean). The square Galois automorphisms still separate it. Lean also proves that sW₂ is not finitely generated.

## The subgroup and its prime subsequence

[Corollary 6.8](../../CatLib/FusionCategory/Signature/IsingDecomposition.lean) gives an explicit additive equivalence from ℤ/32 × (ℕ →₀ ℤ/2) onto the generated subgroup. It sends the first generator to the first class and each later generator to that class minus a multiple of the first with matching double. The coordinate formula and injectivity hold for every infinite subsequence by Remark 6.9.

[Proposition 7.1](../../CatLib/Models/WZW/OddOrthogonal/PrimeDetection.lean) uses the ordered subsequence of all prime ranks. At a selected prime p, the detecting automorphism can fix the signature of any specified pointed class. Separate the factors of 2 and p in a dimension, then prescribe trivial action on the remaining roots of unity. Thus all coefficients of a pointed combination are even. [The Ising class](../../CatLib/FusionCategory/Signature/PointedIsing.lean) has pointed square but is itself anisotropic and nonintegral. This gives the exact intersection generated by twice the SU(2) level-two class.

The separate classification of the kernel on the entire pointed subgroup in Proposition 6.11 remains outside this reader.
