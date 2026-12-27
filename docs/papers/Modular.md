# 01–13 · Modularity, indicators and finiteness

[Paper catalog](../../papers/README.md) · [Standalone applications and axiom checks](../../Tests/InfluentialModular.lean)

For CatLib's low-rank classification work, these results connect three kinds of evidence. Tensor products give exact multiplicities. A ribbon structure gives traces and twists. Arithmetic then controls which data can occur and how many categories can realize them. In particular, the order of the twist can be tested independently by rotation traces and by the kernel of the modular action.

The numbers identify papers, in reading order. A **theorem** below is the indicated result within the stated hypotheses. A **categorical form** translates conformal-field-theory data to the ribbon category setting. A **partial** entry identifies a restriction of a theorem. None of these descriptions assert coverage of every result in a paper.

Write `dᵢ` for a simple ribbon dimension, `D = ∑ᵢ dᵢ²`, `δ² = D`, `θᵢ` for the twist and `Sᵢⱼ` for the unnormalized positive Hopf link. CatLib's translation generator uses `θᵢ⁻¹`. The rotation indexed by `n` acts on degree `n+1`. All category results use actual objects or categorical functors. The intermediate arithmetic may also apply to abstract modular data. The default ground field below is ℂ.

## Dependencies

The arrows give a mathematical route through the results. For example, the paired lifts and the induction trace reduce an indicator to a sum over pairs of simples. The axiom audit follows the actual Lean imports, which also include independent proofs.

```mermaid
flowchart TD
  A["Rigidity, semisimplicity and ribbon traces"] --> V["01 · Hopf characters and Verlinde"]
  A --> T["02, 05 · Twist torsion and order bound"]
  A --> M["03, 04 · Centralizers and factorization"]
  E["Exterior Hom spaces in a Deligne product"] --> S["04 · Factorizable implies trivial Müger center"]
  V --> G["06 · Signed Galois permutations"]
  R["08 · Pivotal rotation"] --> I["09 · Central induction trace and exponent"]
  T --> I
  M --> B["07, 09 · Pair formula for indicators"]
  I --> B
  I --> K["10 · Exact congruence levels"]
  K --> K1["11 · Intersection with Γ₁"]
  G --> H["12 · Squared Galois action on twists"]
  M --> H
  H --> F["13 · Rank-finiteness"]
  K --> F
  U["Cauchy theorem, unit equations and Ocneanu finiteness"] --> F
```

## Structural and arithmetic results

<a id="p01"></a>

### 01 · Erik Verlinde, [Fusion rules and modular transformations in 2D conformal field theory](https://doi.org/10.1016/0550-3213(88)90603-7) (1988)

[Lean reader](../../papers/P1988_Verlinde_FusionRulesAndModularTransformations/Main.lean)

**Categorical form.** A modular ribbon fusion category over an algebraically closed field has
`D Nᵢⱼᵐ = ∑ₐ Sₐᵢ Sₐⱼ Sₐ,ₘᘁ / dₐ`. Here `Nᵢⱼᵐ` counts copies of `m` in `i ⊗ j`. Its image in the ground field enters the formula, which tests proposed fusion rules against braiding data. [`fusionMatrix_conjugation_over` and `categorical_verlinde_over`](../../CatLib/Modular/VerlindeOver.lean) prove simultaneous diagonalization and inversion. Identifying a CFT character transformation with the categorical matrix lies outside this result.

<a id="p02"></a>

### 02 · Cumrun Vafa, [Toward classification of conformal theories](https://doi.org/10.1016/0370-2693(88)91603-6) (1988)

[Lean reader](../../papers/P1988_Vafa_ClassificationOfConformalTheories/Main.lean)

**Categorical form.** The rationality constraints become torsion of the twist on each simple of a ribbon fusion category and torsion of the multiplicative central charge in the modular case. [`simpleTwist_isOfFinOrder`](../../CatLib/TensorCategory/Ribbon/Vafa/Torsion.lean) concerns an endomorphism of the simple itself. [`normalizedGaussSum_isOfFinOrder`](../../CatLib/Modular/GaussSumTorsion.lean) handles either choice of `δ`. This justifies cyclotomic calculations. The proof does not construct Virasoro representations.

<a id="p03"></a>

### 03 · Michael Müger, [On the Structure of Modular Categories](https://arxiv.org/abs/math/0201017v1) (2002)

[Lean reader](../../papers/P2002_Muger_StructureOfModularCategories/Main.lean)

**Theorem 3.2 and Lemma 3.5.** Over an algebraically closed field in arbitrary characteristic, [double centralization](../../CatLib/FusionCategory/MugerModular.lean) recovers every full fusion subcategory A of a modular category. This specializes [Shimizu’s formula](#p04) because the ambient Müger center lies in A. For a spherical pivot, [the dimension identity](../../CatLib/FusionCategory/Dimension/NondegenerateCategorical.lean) gives `dim(A) dim(A′) = D` using categorical dimensions. If A is modular then A′ is modular with the restricted ribbon. The [S-matrix criterion](../../CatLib/FusionCategory/Center/NondegenerateFusion.lean) now works in arbitrary characteristic since factorizability identifies the center with a semisimple Deligne product.

**Theorems 4.2 and 4.5.** For A nondegenerate, [tensor multiplication](../../CatLib/FusionCategory/MugerBraidedDecomposition.lean) gives `A ⊠ A′ ≃ C` even when C is degenerate. [Balancing on exterior pairs](../../CatLib/FusionCategory/MugerRibbonSplitting.lean) identifies the product ribbon. If C is modular, [prime decomposition](../../CatLib/FusionCategory/MugerPrime.lean) iterates this step. Each interior node records a linear ribbon equivalence and the componentwise twist. Each leaf is modular and has only the trivial and whole modular subcategories. A nontrivial proper choice forces its centralizer to be proper too, so both ranks strictly decrease. The proof uses the library’s Deligne universes and asserts existence only. The paper states a ground field F in §2.1. The Lean results still require algebraic closure.

<a id="p04"></a>

### 04 · Kenichi Shimizu, [Non-degeneracy conditions for braided finite tensor categories](https://arxiv.org/abs/1602.06534v2) (2016)

[Lean reader](../../papers/P2016_Shimizu_NondegeneracyConditions/Main.lean)

**Theorem 1.1.** [All four conditions](../../CatLib/TensorCategory/Center/CoendPairing.lean) are equivalent for braided finite tensor categories over algebraically closed fields in arbitrary characteristic. The coend of `Xᘁ ⊗ X` exists. Its canonical Hopf pairing is nondegenerate exactly when the center lift is an equivalence, exactly when the map from elements of the coend to forms is bijective, and exactly when the Müger center is trivial. Injectivity alone suffices. The proof uses [selected coend and transparent-object arguments](../../LICENSES/quantum-topology/README.md) from quantum-topology with CatLib's Deligne product and Mathlib's coend.

**Theorem 4.2, equivalently Theorem 1.1 (2) ↔ (4).** [`trivialMuger_of_factorizable`](../../CatLib/TensorCategory/Center/TransparentObjects.lean) proves (2) ⇒ (4) for a braided tensor category over any field with a Deligne product in CatLib's universes. Full faithfulness of the canonical functor `C ⊠ Cʳᵉᵛ ⥤ Z(C)` suffices. For a transparent object `X`, it gives `X ⊠ 1 ≅ 1 ⊠ X`. The [exterior Hom formula](../../CatLib/CategoryTheory/Abelian/DeligneExteriorHom.lean) then shows that the maps `1 ⟶ X` are jointly epic. Consequently `X` splits as a sum of units even when the category contains nonsplit extensions.

Conversely, [`isFactorizable_iff_muger_finite`](../../CatLib/TensorCategory/Center/FiniteMugerCriterion.lean) proves the criterion over an algebraically closed field in arbitrary characteristic. The positive and negative sections of the center meet only in sums of units. Since the [dimension of the center](../../CatLib/TensorCategory/Center/Dimension.lean) is the square of the dimension of C, the [finite factorization criterion](../../CatLib/TensorCategory/Factorization/DimensionMatching.lean) matches both simples and projective covers. The resulting [Deligne equivalence](../../CatLib/TensorCategory/Factorization/Product.lean) restricts to the canonical functor on pairs. In particular, full faithfulness implies essential surjectivity.

[`isFactorizable_iff_muger`](../../CatLib/FusionCategory/Center/FactorizableCriterion.lean) gives both directions for braided fusion categories over an algebraically closed field of characteristic zero. With a ribbon structure, [the generalized criterion](../../CatLib/FusionCategory/Center/NondegenerateFusion.lean) gives the S-matrix test in any characteristic in the Deligne universes. The [coend criterion](../../CatLib/FusionCategory/Center/CoendCriterion.lean) now also detects modularity by injectivity of the map from elements to forms. In the finite tensor case this implies unimodularity.

**Lemma 4.8.** If ordered multiplication from the Deligne product is a tensor functor, [its image](../../CatLib/TensorCategory/Braided/JoinImage.lean) consists of subquotients of single pairs. The dimensions of the image and intersection multiply to the product of the input dimensions. This requires no braiding on the ambient category. In the braided case these pairs [generate the least full tensor subcategory](../../CatLib/TensorCategory/Braided/TensorJoin.lean) containing both factors. [The dimension computation](../../CatLib/TensorCategory/Braided/JoinDimension.lean) uses the projective covers internal to each subcategory.

**Theorem 4.9.** For any full tensor subcategory D of a braided finite tensor category C over an algebraically closed field, the [centralizer identities](../../CatLib/TensorCategory/Braided/CentralizerDimension.lean) are

- FPdim(D) FPdim(D′) = FPdim(C) FPdim(D ∩ C′),
- D′′ = D ∨ C′.

Here C′ is the Müger center. In the [factorizable case](../../CatLib/TensorCategory/Center/RelativeCentralizer.lean), the two sections of the relative center meet in D′ and [exhaust the relative center by products](../../CatLib/TensorCategory/Factorization/Exhaustion.lean) in the sense that every relative central object is a subquotient of a pair. This gives FPdim(D) FPdim(D′) = FPdim(C) and D′′ = D. The general case follows by [lifting to the Drinfeld center](../../CatLib/TensorCategory/Center/SectionCentralizers.lean) and using [strict monotonicity of dimension](../../CatLib/TensorCategory/SubcategoryDimension.lean).

<a id="p05"></a>

### 05 · Pavel Etingof, [On Vafa's theorem for tensor categories](https://arxiv.org/abs/math/0207007v1) (2002)

[Lean reader](../../papers/P2002_Etingof_VafaTheorem/Main.lean)

**Theorem 4.1.** [`Vafa.quasi_unipotent`](../../CatLib/TensorCategory/Ribbon/Vafa/QuasiUnipotent.lean) gives one positive integer `n` such that `z_Xⁿ − 1` and `(β_YX β_XY)²ⁿ − 1` are nilpotent for all objects. This covers the paper's finite rigid braided categories over ℂ. The proof works over any algebraically closed field for locally finite linear abelian categories with finitely many simple classes and a bilinear rigid braided tensor product.

The [Casimir](../../CatLib/TensorCategory/Ribbon/Casimir.lean) is the Drinfeld map followed by the mate of the Drinfeld map on the left dual. To prove its simple scalars are torsion, [apply rational logarithms](../../CatLib/GroupTheory/RationalLogarithm.lean) to [determinants on Hom spaces](../../CatLib/TensorCategory/Ribbon/Vafa/LogDeterminant.lean). If the largest absolute logarithm on the simples were `M > 0`, choose its sign so that a simple `X` attains `M`. On the fourth tensor power, [doubling each input of the monodromy](../../CatLib/TensorCategory/Ribbon/Vafa/Doubling.lean) forces its logarithmic determinant per dimension to be at least `2M`, while the Casimir identity bounds it by `3M/2`. [Induction on composition series](../../CatLib/CategoryTheory/Abelian/CentralNilpotence.lean) then extends the common exponent from simples to all objects.

**Theorem 5.1.** In characteristic zero, the common order `N` of the simple twists of a modular category satisfies `δ⁵/N` integral over ℤ. This restricts possible twist orders even when `D` is nonintegral. [`modular_twistPeriod_divides_five_halves`](../../CatLib/Modular/VafaDimensionBound.lean) and the [multiplicative central-charge bound](../../CatLib/Modular/VafaCentralChargeBound.lean) cover the semisimple bounds.

**Propositions 6.1 and 6.3.** The [quasi-exponent](../../CatLib/TensorCategory/Center/QuasiExponent.lean) is the least positive power making the double braiding in the center unipotent. Testing a [single generator pair](../../CatLib/TensorCategory/Ribbon/Vafa/UniformPeriod.lean) supplies a uniform nilpotence index, so the definition agrees with the pointwise condition. For representations of a finite-dimensional Hopf algebra over a characteristic-zero field it [equals the Hopf quasi-exponent](../../CatLib/HopfAlgebra/QuasiExponent/Categorical.lean).

For finite tensor categories over an algebraically closed field it is unchanged on passing to the center. The module-dual equality uses the canonical braiding-reversing equivalence of centers for a nonzero linear module category. These comparisons use the usual finite tensor convention with simple unit. Over an algebraically closed field of characteristic zero, the [center of a multifusion category is multifusion](../../CatLib/FusionCategory/Center/Multifusion.lean), and the indicated power of its double braiding is already the identity.

<a id="p06"></a>

### 06 · A. Coste and T. Gannon, [Remarks on Galois symmetry in rational conformal field theories](https://doi.org/10.1016/0370-2693(94)91226-2) (1994)

[Lean reader](../../papers/P1994_Coste_Gannon_GaloisSymmetry/Main.lean)

**Categorical form, chiral fusion ring and modular invariants.** An automorphism of the coefficient field permutes the normalized Hopf characters. Consequently the columns of `s = S / δ` obey `σ(sᵢₐ) = εₐ sᵢ,π(a)` with `εₐ = ±1`. [`galois_columns` and `ribbon_galois_signed_permutation`](../../CatLib/Modular/GaloisPermutation.lean) derive the signs from orthogonality. For the convention see also [Dong–Lin–Ng, (4.2)–(4.5)](https://arxiv.org/pdf/1201.6644v7#page=22).

For any matrix `Z` of nonnegative integers commuting with the categorical `S`, [`ribbon_galois_parity`](../../CatLib/Modular/GaloisParity.lean) proves `Zᵢⱼ = Z_{π(i),π(j)}` and rules out couplings between labels of different signs. This applies to torus partition-function multiplicities once their commutation with the categorical matrix is known.

## Indicators and the modular action

<a id="p07"></a>

### 07 · Peter Bantay, [The Frobenius–Schur indicator in Conformal Field Theory](https://arxiv.org/abs/hep-th/9610192v2) (1996)

[Lean reader](../../papers/P1996_Bantay_FrobeniusSchurIndicator/Main.lean)

**Categorical form, equation (5) at the vacuum.** For a simple `a` in a complex modular category,
`D ν₂(a) = ∑ᵢⱼ Nᵢⱼᵃ dᵢ dⱼ (θᵢ/θⱼ)²`.
[`modular_secondIndicator`](../../CatLib/FusionCategory/Indicators/ModularFormula.lean) derives this formula by decomposing central induction in the basis of paired braided lifts. The [pivotal transpose](../../CatLib/FusionCategory/Indicators/FrobeniusSchur.lean) gives zero for a non-self-dual simple and a sign for a self-dual one. Thus one can test the proposed duality of a label directly. This is the vacuum specialization, without the other two-point blocks.

<a id="p08"></a>

### 08 · Siu-Hung Ng and Peter Schauenburg, [Higher Frobenius–Schur Indicators for Pivotal Categories](https://arxiv.org/abs/math/0503167v2) (2005)

[Lean reader](../../papers/P2005_Ng_Schauenburg_HigherIndicators/Main.lean)

**Theorem 5.1, complex coefficients.** On the invariant tensors of degree `m > 0`, [pivotal rotation](../../CatLib/FusionCategory/Indicators/HigherRotationIndicator.lean) satisfies `Rᵐ = 1`. For a finite-dimensional invariant space, [`cyclicRotationTrace_pow_integral` and `cyclicRotationTrace_conj`](../../CatLib/FusionCategory/Indicators/WindingArithmetic.lean) give integrality in `ℚ(ζₘ)` and conjugation of complementary windings. [`cyclicRotationLinear_conj`](../../CatLib/FusionCategory/Indicators/RotationTransport.lean) transports the operator along any object isomorphism. Invariance under an arbitrary pivotal equivalence of categories is a stronger assertion.

<a id="p09"></a>

### 09 · Siu-Hung Ng and Peter Schauenburg, [Frobenius–Schur Indicators and Exponents of Spherical Categories](https://arxiv.org/abs/math/0601012v3) (2006)

[Lean reader](../../papers/P2006_Ng_Schauenburg_IndicatorsAndExponents/Main.lean)

**Theorems 4.1, 5.5 and 7.7, with the pair formula of 7.5 in the dual convention.** For spherical fusion categories the [induction formula](../../CatLib/FusionCategory/Indicators/HigherIndicator.lean) identifies the trace of `θᵐ` on `I(V)` with `D νₘ(Vᘁ)`. In a modular category [`modular_rotationIndicator`](../../CatLib/FusionCategory/Indicators/ModularFormula.lean) evaluates it by the sum in 07 with power `m`. The [higher Gauss sum equality test](../../CatLib/Modular/HigherGaussSum.lean) and [`frobeniusSchurExponent_dvd_iff`](../../CatLib/FusionCategory/Indicators/Exponent.lean) show that the central twist order divides `m` exactly when `νₘ(V) = dim(V)` for **every object**. Although CatLib defines the exponent using the center, the converse from the traces is proved. In a modular category the [simple rotation test](../../CatLib/FusionCategory/Indicators/ModularFormula.lean) already determines the [order of the twist matrix](../../CatLib/FusionCategory/Grading/RotationBound.lean). The [Bantay sum test](../../CatLib/Modular/RibbonIndicator.lean) works over any algebraically closed field of characteristic zero and does not require a nondegenerate braiding.

<a id="p10"></a>

### 10 · Siu-Hung Ng and Peter Schauenburg, [Congruence Subgroups and Generalized Frobenius–Schur Indicators](https://arxiv.org/abs/0806.2493v3) (2008)

[Lean reader](../../papers/P2008_Ng_Schauenburg_CongruenceSubgroups/Main.lean)

For any `Z ∈ Z(C)` and `V ∈ C` the [signed indicator](../../CatLib/FusionCategory/Indicators/SignedIndicator.lean) allows all integer degrees and windings. At degree zero it is the trace of a [loop on the vacuum multiplicity space](../../CatLib/FusionCategory/Indicators/ZeroDegree.lean). In positive degree [annular reciprocity and Euclidean division](../../CatLib/FusionCategory/Indicators/GeneralizedField.lean) descend from a rotation period involving the degree to the twist period alone. For `N = FSexp(C)`, [all values are cyclotomic integers](../../CatLib/FusionCategory/Indicators/GeneralizedExponent.lean). The automorphism sending `ζ_N` to `ζ_N^a` multiplies the winding by `a` when `a` is coprime to both `N` and the degree.

**Theorems 6.7–6.8, complex coefficients.** For the [canonical linear action of a spherical center](../../CatLib/FusionCategory/Center/CongruenceTheorem.lean) and the [projective action of any modular category](../../CatLib/FusionCategory/Center/ProjectiveCongruence.lean), the kernel contains `Γ(m)` exactly when the twist order divides `m`. This permits calculations in a finite quotient of `SL(2,ℤ)`. [The linear level](#p12) can be larger than the projective one.

<a id="p11"></a>

### 11 · Peter Bantay, [The kernel of the modular representation and the Galois action in RCFT](https://arxiv.org/abs/math/0102149v2) (2001)

[Lean reader](../../papers/P2001_Bantay_KernelOfModularRepresentation/Main.lean)

**Categorical form, Theorem 3.** At the exact twist level `N`, one has `ker ρ ∩ Γ₁(N) = Γ(N)`. The [subgroup lemma](../../CatLib/Modular/CongruenceIntersection.lean) reduces an element of `Γ₁(N)` to a translation power. The [categorical applications](../../CatLib/FusionCategory/Center/CongruenceIntersection.lean) cover the linear center and projective modular representations of 10. A [rank-dependent bound](../../CatLib/FusionCategory/Finiteness/ModularTwists.lean) makes the search for possible twist spectra finite. The RCFT character representation with an arbitrary normalization is outside this proof.

<a id="p12"></a>

### 12 · Chongying Dong, Xingjun Lin and Siu-Hung Ng, [Congruence Property In Conformal Field Theory](https://arxiv.org/abs/1201.6644v7) (2012)

[Lean reader](../../papers/P2012_Dong_Lin_Ng_CongruenceProperty/Main.lean)

**Theorem II(i–ii).** Over an algebraically closed field of characteristic zero the [twelve linear lifts](../../CatLib/Modular/LinearLift.lean) differ by characters. For each lift, put `n = ord(ρ(T))` and let `N` be the twist period. Then `N ∣ n ∣ 12N`, and `Γ(m) ≤ ker ρ` holds exactly when `n ∣ m`. The lift factors through a unique representation of `SL(2, ℤ/n)` with the prescribed entries in `ℚ(ζₙ)`. We use inverse twists for translation.

**Lemma 4.2 and part of Theorem II(iii).** [`centerSquaredTwistSymmetry`](../../CatLib/FusionCategory/Center/WindingOne.lean) treats the canonical center action. For a general complex modular category [`ribbon_galois_twist_ratios`](../../CatLib/FusionCategory/Center/ProjectiveGalois.lean) proves that the character permutation `π` also satisfies `σ²(θᵢ/θⱼ) = θ_{π(i)}/θ_{π(j)}`.

For every cube root γ of the multiplicative central charge, [`ribbon_galois_normalized_twists`](../../CatLib/Modular/LinearGalois.lean) proves the exact relation `σ²(θᵢ/γ) = θ_{π(i)}/γ` from [equation (4.7)](https://arxiv.org/pdf/1201.6644v7#page=22). The [modular relations](../../CatLib/Modular/LinearCongruenceSymmetry.lean) reduce the discrepancy to a cube root of unity. A [central extension argument](../../CatLib/GroupTheory/CubicMultiplier/Descent.lean) kills it by transfer and descent along the levels divisible by nine. This covers the normalized translation and its inverse. The vertex-operator-algebra statements are outside this proof.

<a id="p13"></a>

### 13 · Paul Bruillard, Siu-Hung Ng, Eric C. Rowell and Zhenghan Wang, [Rank-finiteness for modular categories](https://arxiv.org/abs/1310.7050v3) (2013)

[Lean reader](../../papers/P2013_BruillardEtAl_RankFiniteness/Main.lean)

**Theorems 3.9 and 3.1.** The [categorical Cauchy theorem](../../CatLib/FusionCategory/Dimension/Cauchy.lean) identifies the prime ideals containing `D` with those containing the exponent in the corresponding cyclotomic integer ring. A unit equation and rigidity then give [`ModularRankModel.finite` and `finite_modular_family_of_rank_le`](../../CatLib/FusionCategory/Finiteness/RankFiniteness.lean). The quotient is by complex-linear ribbon equivalence. The numbered model uses small Hom types. The family theorem allows independent object and morphism universes. No weak integrality or positivity is assumed. This proves finiteness without claiming an explicit enumeration.

### Related rank results

The [rank finiteness entry point](../../results/ModularRankFiniteness.lean) also checks three extensions to algebraically closed fields of characteristic zero. These use a ground field in `Type`.

* For [weakly integral fusion categories](../../CatLib/FusionCategory/Finiteness/IntegralRank.lean), the class equation for the induced unit gives a bound on FP dimension. The [Hopf algebra application](../../CatLib/FusionCategory/Finiteness/HopfRank.lean) counts simple blocks by the dimension of the center. Quasi-Hopf algebras are classified up to a single normalized twist and algebra isomorphism, and Hopf algebras up to Hopf isomorphism.
* For [braided categories](../../CatLib/FusionCategory/Finiteness/BraidedBound.lean), sphericalization and a bound on the rank of the Drinfeld center reduce the problem to the modular case. [Transfer to a complex model](../../CatLib/FusionCategory/Finiteness/RankTransfer.lean) preserves both rank and global FP dimension.
* For a [fixed finite group](../../CatLib/FusionCategory/Finiteness/CrossedRank.lean), equivariantization has rank at most the original rank times the group order. There are finitely many markings by the representation category. The gauging correspondence gives a crossed braided equivalence preserving the grading and action.

The [family bound for crossed braidings](../../CatLib/FusionCategory/Finiteness/CrossedRankFamily.lean) allows nonfaithful gradings. The field, finite group, object type and morphisms may lie in four independent universes.

**Prime modular categories through rank five.** For ranks two through five over ℂ, [a prime modular category determines a unique based ring in the catalog](../../CatLib/Classification/Modular/Grothendieck.lean). The [WZW classification](../../CatLib/Classification/Modular/WZW.lean) supplies an actual prime modular representative for each of the twelve rings. Here equivalence preserves fusion coefficients on simple classes. Distinct braidings and twists can lead to the same entry.

### How many categories can share the same data?

The [Mignard–Schauenburg reader](../../papers/P20170809_Mignard_Schauenburg_ModularData/README.md) gives two positive modular categories of rank 49 with matching S and T, and arbitrarily large families of pairwise braided-inequivalent examples. [Braided rank finiteness](../../CatLib/FusionCategory/Finiteness/ModularDataFiber.lean) makes each fiber of the modular-data map finite. The [family construction](../../CatLib/FusionCategory/Finiteness/ModularDataMultiplicity.lean) rules out a bound independent of the rank.

## Checking this collection

Run `lake build papers` and `lake env lean Tests/InfluentialModular.lean`. The client compares the S-matrix and factorization tests, applies Bantay's formula to non-self-dual simples, recovers the projective period from rotation traces, and computes the vacuum correction in the Galois action. Its `#print axioms` block follows the reader in source order.
