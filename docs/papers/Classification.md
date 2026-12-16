# 51–57 · Classification and dimensions of fusion categories

[Paper catalog](../../papers/README.md) · [Standalone applications and axiom checks](../../Tests/InfluentialClassification.lean)

For a short list of simple objects, a multiplication table is the first stage of classification. Its entries count copies of simple objects in tensor products. A single table can support several inequivalent associators, braidings or twists. The entries below distinguish table classification, tensor realization and restrictions on modular data. They concern complex fusion categories. Dates give the first arXiv posting.

Write `Nᵢⱼᵏ = dim Hom(Xₖ, Xᵢ ⊗ Xⱼ)`, `dᵢ = FPdim(Xᵢ)` and `FPdim(C) = ∑ᵢ dᵢ²`. The intrinsic global dimension `dim(C)` is the sum of squared norms. A pseudo-unitary category satisfies `dim(C) = FPdim(C)`. Its Galois conjugates need not satisfy that equality.

## Dependencies

These are mathematical dependencies. The client imports the Lean reader alone.

```mermaid
flowchart TD
  A["Spherical cover and central induction"] --> B["51 · Rank two"]
  A --> C["52 · Rank three"]
  A --> D["53 · Rank four with a dual pair"]
  D --> E["54 · Near-group order bound for C₃"]
  F["28 · Square-class grading"] --> G["55 · Nonintegral simple in dimension pq"]
  H["Prime dimension and equal component dimensions"] --> G
  A --> I["56 · Reciprocal-square bound"]
  J["Galois action and integral dimensions"] --> K["56 · Finitely many possible tables"]
  B --> L["57 · Rank-two Hopf links"]
  M["01 · Modular orthogonality"] --> L
```

## Classification in small rank

<a id="p51"></a>

### 51 · Viktor Ostrik, [Fusion categories of rank 2](https://arxiv.org/abs/math/0203255v1) (2002)

[Lean reader](../../papers/P2002_Ostrik_FusionCategoriesRank2/Main.lean)

**Theorem 2.1 and the ring part of the Main Theorem.** For the nonunit simple `X`, write `X² = 1 + nX` in the Grothendieck ring. [`Presentation.coefficient_le_one` and `classification`](../../CatLib/Classification/RankTwo/MainTheorem.lean) rule out every `n ≥ 2` and give based isomorphisms for the two surviving cases. [Parity-graded vector spaces and Fibonacci](../../CatLib/Models/RankTwo/Realizations.lean) realize both rings. A [braiding exists for positive multiplicity](../../CatLib/Classification/RankTwo/Center/CenterBraiding.lean) by Corollary 2.1. Counting all four tensor equivalence classes requires the remaining associator classification.

<a id="p52"></a>

### 52 · Victor Ostrik, [Pivotal fusion categories of rank 3](https://arxiv.org/abs/1309.4822v1) (2013)

[Lean reader](../../papers/P2013_Ostrik_PivotalFusionCategoriesRank3/Main.lean)

**Theorem 1.1, partial.** [`RankThree.theorem_1_1`](../../CatLib/Classification/RankThree/MainTheorem.lean) proves that the category admits a spherical structure and realizes exactly one of five based rings. They are the pointed cyclic ring, the even part of SU(2) at level five, Ising, the representation ring of `S₃`, and the even part of `E₆`. Every row has a unitary realization. The proof works without a supplied pivot and gives a [dimension test](../../CatLib/Classification/RankThree/Consequences.lean) distinguishing the five rows. Identifying every realization up to tensor equivalence, including twisted and Galois variants, is outside this statement.

<a id="p53"></a>

### 53 · Hannah K. Larson, [Pseudo-unitary non-self-dual fusion categories of rank 4](https://arxiv.org/abs/1401.1879v2) (2014)

[Lean reader](../../papers/P2014_Larson_NonSelfDualRank4/Main.lean)

**Theorem 1.1, necessary condition.** Order the simples as `(𝟙, Y, X, Xᘁ)` with `X ≇ Xᘁ`. The new [`dualPair_tables`](../../CatLib/Classification/RankFour/DualPairTables.lean) restricts the table in that very order to [two families](../../CatLib/Classification/RankFour/DualPairFamilies.lean). In the first family `X` generates three invertibles and the multiplicity of `Y` in `Y²` is [0, 2, 3 or 6](../../CatLib/Classification/RankFour/NearGroupBound.lean). In the second, `Y` exchanges the dual pair and `X² = Y + c(X + Xᘁ)` with [`c ≤ 1`](../../CatLib/Classification/RankFour/SFamilyClassification.lean). This sharpens the paper's `c ≤ 2`. [Sphericality follows from the dual pair](../../CatLib/Classification/RankFour/DualPairSpherical.lean), so the Lean restriction also covers categories without any assumed pseudo-unitarity. It does not supply realizations of every surviving table.

## Structure and arithmetic

<a id="p54"></a>

### 54 · Jacob Siehler, [Near-group categories](https://arxiv.org/abs/math/0209073) (2002)

[Lean reader](../../papers/P2002_Siehler_NearGroupCategories/Main.lean)

**§1 and Theorem 1.1, partial.** For a group of invertible labels and one remaining simple `M`, [`category_nearGroup_square`](../../CatLib/FusionCategory/Grothendieck/NearGroup.lean) derives `[M]² = ∑_g [g] + m[M]` from isomorphisms of tensor products. For **abelian** `G` and `m > 0`, the order bound is `|G| ≤ m + 1`. The abelian hypothesis matters. Nikshych and Ostrik give a [dihedral counterexample of order eight with multiplicity two](https://arxiv.org/pdf/1309.4822#page=22) and prove the [abelian bound in Theorem A.14(i)](https://arxiv.org/pdf/1309.4822#page=25).

For a complex fusion category with the specified dual-pair numbering and table `nearGroupC3 m`, [`nearGroupC3_order_control`](../../CatLib/Classification/RankFour/DualPairTables.lean) proves the bound for `G = C₃`. Equality implies that the fusion table is the representation table of `A₄`. Strict inequality is equivalent to `3 ∣ m`. The general abelian bound and maximal-order associator classification remain outside the proof. For `m = 0` see [31](Fusion.md#p31).

<a id="p55"></a>

### 55 · Pavel Etingof, Shlomo Gelaki and Viktor Ostrik, [Classification of fusion categories of dimension pq](https://arxiv.org/abs/math/0304194) (2003)

[Lean reader](../../papers/P2003_Etingof_Gelaki_Ostrik_DimensionPQ/Main.lean)

**Theorem 3.1, partial.** For primes `p < q` and `FPdim(C) = pq`, a nonintegral simple `X` forces `p = 2`. The new [`FusionGrading.nonintegral_two_prime`](../../CatLib/FusionCategory/Grading/TwoPrimeNonintegral.lean) produces a faithful binary grading whose neutral part is pointed of dimension `q`. The other component contains just the class of `X` and `FPdim(X)² = q`. The construction first obtains a binary quotient of the square-class grading, a step that works for any weakly integral category with a nonintegral simple. Turning these data into an explicit Tambara–Yamagami equivalence and proving the integral branch of Theorem 1.1 are separate remaining steps.

<a id="p56"></a>

### 56 · Victor Ostrik, [Remarks on global dimensions of fusion categories](https://arxiv.org/abs/1804.08761) (2018)

[Lean reader](../../papers/P2018_Ostrik_GlobalDimensions/Main.lean)

**Theorem 3.1.1, partial.** For a spherical category and any finite family of distinct one-dimensional characters of its Grothendieck ring, [`reciprocal_square_first_moment`](../../CatLib/FusionCategory/Indicators/GlobalCodegreeMoments.lean) proves `2 ∑ᵢ 1/fᵢ² ≤ 1 + 1/D` with formal codegrees `fᵢ` and a Galois conjugate `D` of the global dimension. This is a numerical exclusion test on candidate character tables. A complete character family suffices in the commutative case. Higher-dimensional irreducible representations are missing in the noncommutative case.

**Theorem 5.1.1, partial.** For fixed intrinsic dimension and a family in which each category has a pseudo-unitary Galois conjugate, [`bounded_tables_of_conjugate_dimension`](../../CatLib/FusionCategory/Finiteness/ConjugateDimension.lean) bounds the ranks and places the multiplication tables in [finite sets](../../CatLib/FusionCategory/Finiteness/WeaklyIntegral.lean). The conjugating automorphism may differ across the family. For small morphism spaces, [`finite_tensor_family_of_conjugate_dimension`](../../CatLib/FusionCategory/Finiteness/ConjugateDimension.lean) then selects finitely many representatives up to linear tensor equivalence. Removing the assumption of a pseudo-unitary conjugate remains open in this development.

## Modular realizations

<a id="p57"></a>

### 57 · Eric Rowell, Richard Stong and Zhenghan Wang, [On classification of modular tensor categories](https://arxiv.org/abs/0712.1377v4) (2007)

[Lean reader](../../papers/P2007_Rowell_Stong_Wang_ClassificationOfModularCategories/Main.lean)

**Theorem 3.1 for categorical realizations.** For any complex modular category of rank two, the new [`RankTwo.modular_matrix`](../../CatLib/Classification/RankTwo/ModularMatrix.lean) computes the unnormalized positive Hopf-link matrix in the order `(𝟙, X)` as `[[1,d],[d,−1]]`. Here `d` is the ribbon dimension of `X`, with `d² = 1` or `d² = 1 + d`. Orthogonality determines the bottom right entry, and 51 supplies the alternatives for `d`. The classification of abstract modular symbols and the paper's rank-three and rank-four modular classifications are beyond this result.
