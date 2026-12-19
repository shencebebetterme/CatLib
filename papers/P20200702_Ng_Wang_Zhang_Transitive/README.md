# Modular categories with transitive Galois actions

Siu-Hung Ng, Yilong Wang and Qing Zhang · [arXiv v3](https://arxiv.org/abs/2007.01366v3) · [Reader](Main.lean) · [Axiom checks](../../Tests/TransitiveModular.lean)

The central statement is [`Transitive.ribbon_classification`](../../CatLib/Modular/Transitive/RibbonClassification.lean) for categories with small morphism spaces. For a modular ribbon structure on a complex braided fusion category, it characterizes transitivity by a family of pairwise centralizing prime fusion subcategories generating the category. The factors have distinct prime twist orders greater than three. Each factor is ribbon equivalent to a Galois conjugate of the even SU(2) category at level two less than its twist order. The [modular-data version](../../CatLib/Modular/Transitive/Classification.lean) also applies in larger morphism universes.

## Checked results

| Source | Lean result and scope |
| --- | --- |
| §3 | [Action](../../CatLib/Modular/Transitive/Action.lean) uses the vacuum orbit of normalized Hopf-link characters. [Field](../../CatLib/Modular/Transitive/Field.lean) proves regularity, the degree and generation statements, and the unit property of the entries. Transitivity is equivalent to integral linear independence of the simple Perron dimensions. |
| Theorem 3.11 | [Decomposition](../../CatLib/Modular/Transitive/Decomposition.lean) gives a unique internal factorization. Multiplication gives the simple-label bijections and an equivalence on a supplied Deligne tensor product in the indicated universes. |
| Theorem 5.14 | [Squarefree](../../CatLib/Modular/Transitive/Squarefree.lean) and [Irreducible](../../CatLib/Modular/Transitive/Irreducible.lean) prove squarefreeness, exclusion of 2 and 3, distinct twists, one orbit under squares, and irreducibility for arbitrary nonzero normalizations of the two generators. |
| Theorem 6.3 | [PrimeLevel](../../CatLib/Modular/Transitive/PrimeLevel.lean) proves that every nontrivial prime transitive category has prime twist order. |
| Theorems 6.4 and 6.5 | [EvenData](../../CatLib/Modular/Transitive/EvenData.lean) identifies all fusion multiplicities with `SlTwo.evenTable (p-2)`, the dimensions, the full S-matrix, and the twists. [Support](../../CatLib/Modular/Transitive/Support.lean) recovers each prime factor from its twist orders. [Classification](../../CatLib/Modular/Transitive/Classification.lean) proves both directions of the internal modular-data criterion. |

## Proof route

1. A prime-order power of translation has at most half the nonzero residues as eigenvalues. A repeated prime would give a quadratic sequence of eigenvalues in a square-zero congruence layer, contradicting this bound.
2. The diagonal involutions act transitively on each twist fiber. A cyclic basis on their simultaneous eigenspaces computes a determinant for each local modular group. This forces the involutions to act by scalars on the vacuum eigenspace.
3. A coprime factorization of the level gives a rank-one rectangle through the vacuum in the Hopf matrix. The tensor-generator criterion rules this out for a prime category.
4. At prime level the split regular classes have trace zero. [Prime Fourier minors](../../CatLib/NumberTheory/PrimeFourier/Vanishing.lean) make these conditions determine the diagonal entries. The unipotent trace fixes the global dimension. Galois transport and [independence of the dimensions](../../CatLib/Modular/Transitive/Signs.lean) then recover the fusion coefficients and resolve the signs.
5. For the converse, the Chinese remainder theorem realizes a prescribed character on each factor by a single cyclotomic power. The characters agree on the whole category because products of simples from complementary factors are simple.

## Recognition by a generator

[Tower fullness](../../CatLib/FusionCategory/FusionChannels/TowerFullness.lean) proves an intermediate result for Lemma 4.2. A [comparison of translations](../../CatLib/CategoryTheory/Monoidal/TensorLink.lean) preserving evaluation and coevaluation on a simple self-dual generator lifts all endomorphisms of its tensor powers if each power adds at most one new simple with multiplicity one over the power two steps earlier. Modulo the maps factoring through the earlier power, the identity spans the endomorphisms. [Duality](../../CatLib/CategoryTheory/Monoidal/TensorLinkPowers.lean) rotates both legs of the factorization into endomorphisms of the intervening power.

[Generator recognition](../../CatLib/FusionCategory/FusionChannels/GeneratorRecognition.lean) then constructs a braided tensor structure on the given linear functor. It requires a unit isomorphism, a comparison preserving the self-crossing and duality, and an even power containing every simple. The proof extends the comparison to the summands of that power and checks coherence using maps from the same power.

[Tadpole recognition](../../CatLib/Models/SlTwo/TadpoleRecognition.lean) proves the categorical step for the even fusion graph at odd level, over algebraically closed fields of characteristic zero with small morphism spaces. Two categories with this labelled graph and matching simple dimensions and twists admit a label-preserving linear braided equivalence respecting the twists on all objects. The proof unfolds the [graph](../../CatLib/Models/SlTwo/Tadpole.lean) to a path. The [ribbon trace](../../CatLib/Models/SlTwo/TadpoleTrace.lean) fixes the ratios of the coefficients of opposite edges. This lets us [match dualities](../../CatLib/Models/SlTwo/TadpoleDuality.lean). The trace and square of the [self-crossing](../../CatLib/Models/SlTwo/TadpoleSpectrum.lean) resolve both eigenvalue signs.

[Cyclotomic normalization](../../CatLib/Modular/Transitive/AlcovePhase.lean) matches both [even SU(2) labels](../../CatLib/Modular/Transitive/EvenModel.lean) and the twist convention with a single automorphism of ℂ over ℚ. [Recognition](../../CatLib/Modular/Transitive/Recognition.lean) yields Theorem 6.4’s equivalence. For the reverse implication in 6.5, [Perron independence](../../CatLib/Modular/Transitive/EvenPerron.lean) follows from the distinct conjugates of the dimension of the weight-two object. This part uses only the fusion ring.

[Enumeration](../../CatLib/Modular/Transitive/Enumeration.lean) completes Theorem 6.4. At prime twist order p greater than three, [each category has a parameter](../../CatLib/Modular/Transitive/Parameter.lean) among the primitive p-th roots. Every such parameter occurs in a conjugate of the even SU(2) model, which is [prime and transitive of order p](../../CatLib/Modular/Transitive/EvenPrime.lean). Two such categories are ribbon equivalent exactly when their parameters agree. There are p − 1 parameters.

## Super-modular categories

[SuperAction](../../CatLib/Modular/Transitive/Fermion.lean) requires a braided copy of sVec equal to the Müger center and a transitive orbit of normalized Hopf-link rows. The [row calculation](../../CatLib/Modular/Transitive/SuperRows.lean) identifies equal rows exactly with the two labels in a fermion orbit. It works for both signs of the fermion dimension.

* [Lemma 7.3 and Theorem 7.4](../../CatLib/Modular/Transitive/SuperSplit.lean) use an internal splitting. A nondegenerate subcategory and the transparent subcategory generate the ambient category. Transitivity is equivalent to transitivity of the first factor. For small morphism spaces this yields the ribbon classification of the modular factor, with the transparent factor carrying the inherited ribbon.
* [Theorem 7.6](../../CatLib/Modular/Transitive/SuperUnits.lean) gives totally real algebraic units for all entries, and [the field generated by the global dimension](../../CatLib/Modular/Transitive/SuperField.lean) equals both the dimension field and the field generated by the S-matrix. Part (ii) compares the squares at **different** labels in a reduced set. The printed inequality repeats the same subscript. Only the unit and the fermion have integral squared dimension.
* [Fusion subcategories](../../CatLib/Modular/Transitive/SuperSubcategory.lean) are modular or super-modular according as they omit or contain the fermion. The [Tannakian exclusion](../../CatLib/Modular/Transitive/SuperTannakian.lean) applies to any fully faithful linear braided embedding from a Tannakian category.

[Theorem 7.13](../../CatLib/Modular/Transitive/SuperDecomposition.lean) uses the [minimal subcategories](../../CatLib/Modular/Transitive/SuperPrime.lean) strictly above the transparent subcategory. Their [unique family](../../CatLib/Modular/Transitive/SuperFactorization.lean) generates the ambient category, and removing any member gives exactly the factors of its relative centralizer. This describes all orderings, with sVec as the empty product. At each step the [two complementary subcategories](../../CatLib/Modular/Transitive/SuperComplement.lean) centralize one another, intersect in sVec and carry the inherited ribbon. Multiplication preserves the twists on exterior pairs. In the universes of the super Witt library the [two embeddings](../../CatLib/Modular/Transitive/SuperRelativeProduct.lean) implement its relative product.

The [mixed-product lemma](../../CatLib/FusionCategory/SuperWitt/MixedProduct.lean) works in characteristic zero without transitivity. Two simple objects from subcategories intersecting inside the fermionic center have simple tensor product. For [inequivalence](../../CatLib/Modular/Transitive/SuperInequivalence.lean), invariance of squared norms forces every fully faithful linear tensor functor between subcategories above the center to preserve each fermion orbit. Distinct minimal factors therefore admit no such functor.

## Remaining scope

The nonsplit examples in Propositions 7.14 and 7.15 remain open here.
