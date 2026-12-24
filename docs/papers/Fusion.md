# 27–38 · Fusion categories, extensions and obstructions

[Paper catalog](../../papers/README.md) · [Standalone applications and axiom checks](../../Tests/InfluentialFusion.lean)

A proposed fusion rule prompts three questions. Does it admit any tensor category? Can the realizations be classified up to tensor equivalence? Which properties survive a change of field? These papers give structural constructions and tests that can be used before or after solving the pentagon. Dates refer to first arXiv submissions where available. The scope below concerns the indicated results only. **Partial** identifies a particular missing hypothesis, direction or construction.

Write `K₀(C)` for the Grothendieck ring, `dᵢ = FPdim(Xᵢ)` for the Frobenius–Perron dimensions of the simples and `FPdim(C) = ∑ᵢ dᵢ²`. A marked realization specifies which basis vector corresponds to each simple class. Unless specified, the field is algebraically closed of characteristic zero. Results 27, 31 and 33 on numbered realizations use small morphism spaces and allow larger types of objects.

## Dependencies

The arrows describe mathematical prerequisites and useful ways to combine the results. The Lean reader imports the proof modules directly.

```mermaid
flowchart TD
  A["38 · Infinitesimal deformations"] --> R["Formal rigidity"]
  B["35 · Relative resolution"] --> D["34 · Positive degree vanishing"]
  D --> R
  R --> F["27 · Finiteness"]
  G["Finite type parameter spaces and gauge orbits"] --> F
  U["28 · Universal grading"] --> N["29 · Cyclic tower"]
  H["Burnside theorem and invariance under Morita equivalence"] --> N
  P["Balanced products and group cohomology"] --> E["30 · Marked extensions"]
  T["Fusion rules and associator reconstruction"] --> Y["31 · Self-duality rules"]
  T --> V["33 · Rigid integral models"]
  Q["Simple pairings and vacuum contractions"] --> V
  S["Spherical cover and central induction"] --> C["32 · Formal codegrees"]
  Z["Braided realization and character theory"] --> L["36 · Dual Schur positivity"]
  L --> M["37 · Higher character inequalities"]
```

## Finiteness and structure

<a id="p27"></a>

### 27 · Pavel Etingof, Dmitri Nikshych and Viktor Ostrik, [On fusion categories](https://arxiv.org/abs/math/0203060v11) (2002)

[Lean reader](../../papers/P2002_Etingof_Nikshych_Ostrik_OnFusionCategories/Main.lean)

**Theorems 2.28, 2.30 and 2.31, finiteness.** Fixing the based ring leaves finitely many [fusion](../../CatLib/FusionCategory/Finiteness/Categorifications.lean) and [multifusion](../../CatLib/FusionCategory/Finiteness/MultifusionRealizations.lean) realizations up to linear tensor equivalence, forgetting the marking. The latter includes decomposable units. Between two fixed multifusion categories [`finite_tensorFunctors_to_multifusion`](../../CatLib/FusionCategory/Finiteness/MultifusionTargets.lean) gives finitely many representatives of any family of linear additive tensor functors up to monoidal natural isomorphism. Thus even when the associators and tensorators vary, this classification has a finite answer. Separate proofs give formal rigidity of [fusion associators](../../CatLib/FusionCategory/Rigidity/ThirdVanishing.lean) and [tensor functors](../../CatLib/FusionCategory/Rigidity/SecondVanishing.lean).

<a id="p28"></a>

### 28 · Shlomo Gelaki and Dmitri Nikshych, [Nilpotent fusion categories](https://arxiv.org/abs/math/0610726v2) (2006)

[Lean reader](../../papers/P2006_Gelaki_Nikshych_NilpotentFusionCategories/Main.lean)

**Theorems 3.5 and 3.10, Corollaries 3.7 and 3.11.** The [universal grading](../../CatLib/FusionCategory/Grading/CentralSeries.lean) is faithful, has the adjoint subcategory as its neutral part and maps onto any faithful grading. Weak integrality gives a [grading by rational square classes](../../CatLib/FusionCategory/FusionCategoryIntegrality.lean) of the positive integers `dᵢ²`. Odd integral `FPdim(C)` forces every object to have integral FP dimension. The new [`property_eq_units_of_trivial_grading`](../../CatLib/FusionCategory/Grading/NilpotentTower.lean) uses the central series to identify a fusion subcategory with trivial universal grading inside a nilpotent category. It consists precisely of sums of tensor units. This supplies the stopping condition in 29.

<a id="p29"></a>

### 29 · Pavel Etingof, Dmitri Nikshych and Victor Ostrik, [Weakly group-theoretical and solvable fusion categories](https://arxiv.org/abs/0809.3031v2) (2008)

[Lean reader](../../papers/P2008_Etingof_Nikshych_Ostrik_WeaklyGroupTheoretical/Main.lean)

**Theorem 3.1.** [`categoricallyMoritaEquivalent_iff_equivalentCenters`](../../CatLib/FusionCategory/Center/MoritaCriterion.lean) detects categorical Morita equivalence by a linear braided equivalence of Drinfeld centers. The converse constructs the Morita witness.

**Theorem 1.6, partial.** For `FPdim(C) = pᵃ qᵇ` the new [`solvable_of_two_prime_dimension`](../../CatLib/FusionCategory/Grading/NilpotentTower.lean) refines any nilpotent Morita partner to a cyclic tower. At each stage the order of the universal grading group divides the current dimension. Burnside's theorem gives a prime cyclic quotient when the group is nontrivial. The neutral subcategory then has strictly smaller dimension. The proof works for every weakly group-theoretical category in these dimensions. The [prime-power case over ℂ](../../CatLib/FusionCategory/Grading/PrimePowerSolvability.lean) is unconditional. Proving weak group-theoreticity in general two-prime dimension remains open in this development.

<a id="p30"></a>

### 30 · Pavel Etingof, Dmitri Nikshych and Victor Ostrik, with an appendix by Ehud Meir, [Fusion categories and homotopy theory](https://arxiv.org/abs/0909.3140v2) (2009)

[Lean reader](../../papers/P2009_Etingof_Nikshych_Ostrik_FusionCategoriesAndHomotopy/Main.lean)

**Theorem 6.1, algebraic classification in Theorem 1.3 and §8.** For a faithful grading with neutral part `B`, the [component product](../../CatLib/FusionCategory/Grading/InvertibleComponents.lean) realizes `C_g ⊠_B C_h ≃ C_{gh}`. Each component is invertible, with inverse in degree `g⁻¹`. Starting from a multiplicative family of invertible bimodule classes, [`extension_iff`](../../CatLib/FusionCategory/Grading/ExtensionObstructions.lean) tests the successive obstructions in `H³(G, Inv(Z(B)))` and `H⁴(G, kˣ)`. When each vanishes, the choices form respectively an [H² torsor](../../CatLib/FusionCategory/Grading/ProductClasses.lean) and an [H³ torsor](../../CatLib/FusionCategory/Grading/ProductObstruction.lean). For finite `G`, [`markedBrauerPicardClassification`](../../CatLib/FusionCategory/Grading/MarkedClasses.lean) identifies the resulting classes with graded extensions up to tensor equivalence respecting the grading and the marked neutral embedding. The topological formulation in terms of maps of classifying spaces is outside this comparison.

<a id="p31"></a>

### 31 · Daisuke Tambara and Shigeru Yamagami, [Tensor Categories with Fusion Rules of Self-Duality for Finite Abelian Groups](https://doi.org/10.1006/jabr.1998.7558) (1998)

[Lean reader](../../papers/P1998_Tambara_Yamagami_SelfDualFusionRules/Main.lean)

**Classification, §3.** Take invertible labels `A` and one more simple `m`, with `a ⊗ m ≅ m ≅ m ⊗ a` and `m ⊗ m ≅ ⨁ a`. The [reconstruction theorem](../../CatLib/Models/TambaraYamagami/ClassificationTheorem.lean) forces commutativity of the group and recovers a split fusion category with these rules up to linear tensor equivalence. The parameters are a nondegenerate symmetric bicharacter `χ` and a scalar `τ` with `|A| τ² = 1`. [`equivalent_iff`](../../CatLib/Models/TambaraYamagami/EquivalenceCriterion.lean) identifies exactly the ambiguity from isometry of bicharacters with the same scalar. This gives a family where both reconstruction and the reduction test in 33 can be carried through explicitly.

## Arithmetic and specialization

<a id="p32"></a>

### 32 · Victor Ostrik, [On formal codegrees of fusion categories](https://arxiv.org/abs/0810.3242v2) (2008)

[Lean reader](../../papers/P2008_Ostrik_FormalCodegrees/Main.lean)

**Theorem 1.2.** For any irreducible representation of the Grothendieck ring of a multifusion category, the [Schur element acts by the formal codegree](../../CatLib/FusionRing/Codegree/SchurScalar.lean). Its principal ideal in the algebraic integers is Galois-stable. A [nonzero simple unit summand](../../CatLib/FusionCategory/Dimension/DiagonalRepresentation.lean) gives an irreducible representation of the corresponding fusion block. [Compressing the Schur element](../../CatLib/FusionRing/Codegree/Corner.lean) preserves the codegree. This handles a decomposable unit and needs no pivot or indecomposability assumption.

The [complex result](../../CatLib/FusionCategory/Dimension/MultifusionCodegree.lean) allows arbitrary category universes. The [field transfer](../../CatLib/FusionCategory/Dimension/CodegreeRealization.lean) allows distinct algebraically closed base and coefficient fields of characteristic zero. Its number-field realization uses a base field in `Type` and morphisms in `Type`. The representation can be in any universe. The complex fusion case also has [integrality of `dim(C) / f`](../../CatLib/FusionCategory/Dimension/IntrinsicCodegree.lean).

**Corollaries 1.3 and 1.4 and Theorem 1.8.** The [Perron character](../../CatLib/FusionCategory/Dimension/PerronDNumber.lean) gives the d-number property for the global Frobenius–Perron dimension. The [signed Galois action](../../CatLib/Modular/DNumber.lean) gives integral ratios for the normalization and simple dimensions of modular data. Applied to the center of [canonical sphericalization](../../CatLib/FusionCategory/Sphericalization/CanonicalDimensions.lean), this proves that the [intrinsic global dimension and the squared norm of every braided simple](../../CatLib/FusionCategory/Dimension/CategoricalDNumber.lean) are d-numbers. The squared-norm statement uses a braided fusion category and allows a degenerate braiding.

<a id="p33"></a>

### 33 · Pavel Etingof and Shlomo Gelaki, [Reductions of tensor categories modulo primes](https://arxiv.org/abs/1102.2517v1) (2011)

[Lean reader](../../papers/P2011_Etingof_Gelaki_ReductionModuloPrimes/Main.lean)

**Proposition 2.7, partial.** The new [`FusionCategory.finite_bad_recoupling_primes`](../../CatLib/FusionCategory/GoodReduction/Existence.lean) starts with an arbitrary fusion category. A [normalization of simple duality pairings](../../CatLib/CategoryTheory/Monoidal/Duality/PrescribedEvaluation.lean) proves that the [two vacuum contractions](../../CatLib/FusionCategory/FusionMultiplicity/VacuumCriterion.lean) of its associator and inverse are equal units. Thus duality survives specialization, with unrestricted tensor multiplicities. For a marked realization [`Categorification.specialize_away_from`](../../CatLib/FusionCategory/GoodReduction/Existence.lean) gives one finite type model of the original associator and a nonzero integer `m`. At every prime `p ∤ m` there exists a specialization over a finite field of characteristic `p` whose geometric fiber is a fusion category with the same multiplication table as the original category in every ordering of the labels.

The [valuation criterion](../../CatLib/FusionCategory/GoodReduction/Valuation.lean) allows a choice of valuation subring. The identification with the specific p-adic lifting setup of Definition 2.1 remains to be proved. For this reduction notion, [`goodPrime_simple_dimension`](../../CatLib/FusionCategory/GoodReduction/Dimension.lean) proves the necessary direction of Theorem 3.5 over ℂ for group-theoretical categories. Sufficiency in that generality remains open here. For the family in 31, [`goodPrime_iff`](../../CatLib/Models/TambaraYamagami/GoodReduction.lean) gives the exact criterion `p ∤ |A|`.

## Rigidity, cohomology and categorification tests

<a id="p34"></a>

### 34 · Azat M. Gainutdinov, Jonas Haferkamp and Christoph Schweigert, [Davydov–Yetter cohomology, comonads and Ocneanu rigidity](https://arxiv.org/abs/1910.06094v2) (2019)

[Lean reader](../../papers/P2019_Gainutdinov_Haferkamp_Schweigert_DavydovYetterCohomology/Main.lean)

**Corollary 3.18, fusion-source case.** For a linear additive tensor functor from a fusion category to a Hom-finite linear monoidal target with additive tensor product, [`Multilinear.ocneanu`](../../CatLib/FusionCategory/Rigidity/ConventionalComplex.lean) gives vanishing of positive-degree Davydov–Yetter cohomology. The second coefficient must have a right dual in the relative center. For functors between fusion categories [the dual lifts automatically](../../CatLib/TensorCategory/Center/RelativeRigidRight.lean), so both coefficients are arbitrary. [`exists_primitive`](../../CatLib/FusionCategory/Rigidity/Ocneanu.lean) constructs primitives in the cobar model. This explains why first-order deformations in 38 disappear in this setting. A general comparison with comonad cohomology outside the fusion-source case is beyond this entry.

<a id="p35"></a>

### 35 · Matthieu Faitg, Azat M. Gainutdinov and Christoph Schweigert, [Davydov–Yetter cohomology and relative homological algebra](https://arxiv.org/abs/2202.12287v4) (2022)

[Lean reader](../../papers/P20220224_Faitg_Gainutdinov_Schweigert_RelativeHomologicalAlgebra/Main.lean)

**Theorem 1 and Corollary 4.7, partial.** Under the categorical hypotheses of 34, in arbitrary characteristic, [`forgetSplitting` and `injective_term`](../../CatLib/FusionCategory/Rigidity/DavydovYetter.lean) realize a relative injective resolution split after forgetting the half-braiding. [`Multilinear.comparisonIso` and `cohomologyEquiv`](../../CatLib/FusionCategory/Rigidity/ConventionalComplex.lean) identify the resulting relative Ext model with the conventional cochains and their cohomology in every degree. This makes homological methods available for natural families of maps. The general nonsemisimple source and the paper's Yoneda product comparison are outside this proof.

<a id="p36"></a>

### 36 · Zhengwei Liu, Sébastien Palcoux and Jinsong Wu, [Fusion bialgebras and Fourier analysis](https://arxiv.org/abs/1910.12059v5) (2019)

[Lean reader](../../papers/P2019_Liu_Palcoux_Wu_FusionBialgebras/Main.lean)

**Scope.** The paper uses two weight conventions. The construction from a nonnegative real fusion basis uses the intrinsic dimensions `dᵢ`. [Definition 2.13](../../CatLib/FusionRing/Analysis/FourierPair.lean) permits other positive weights `wᵢ` even after canonical normalization. The mass of point `i` is `wᵢ²`. Below, *standard* means `wᵢ = dᵢ`, equivalently that the weights are multiplicative. The Lean results distinguish the two settings. Norm parameters are reciprocals, so zero denotes the operator norm. All analytic results here concern finite-dimensional tracial algebras.

**§2.** [Perron–Frobenius weights](../../CatLib/FusionRing/Analysis/PerronWeights.lean) give the dimensions and the [operator norms](../../CatLib/FusionRing/Analysis/FourierBound.lean) in Proposition 2.6. The [construction and Plancherel formula](../../CatLib/FusionRing/Analysis/WeightedFourier.lean) allow real nonnegative coefficients. [Gauge normalization](../../CatLib/FusionRing/Analysis/NormalizedPair.lean) preserves the distinguished basis. Uniqueness in Theorem 2.17 uses positive rays as in its proof. [Signed multiples](../../CatLib/FusionRing/Analysis/TwoPointFourier.lean) can give different bases. The [dual Jones condition](../../CatLib/FusionRing/Analysis/DualJones.lean) in Proposition 2.35 holds exactly at the standard weights. Trace-preserving self-duality of a canonical pair forces rank one. The [unitary matrix and symmetry test](../../CatLib/FusionRing/Analysis/SelfDualMatrix.lean) and [Verlinde formula](../../CatLib/FusionRing/Analysis/FourierVerlinde.lean) retain the general scale, with a [balanced two-point example](../../CatLib/FusionRing/Analysis/BalancedFourier.lean).

**§§3 and 8.** The [two reciprocity identities](../../CatLib/FusionRing/Analysis/FourierReciprocity.lean) work before normalization. Self-duality and positivity of the linearized diagonal each imply dual Schur positivity. [Triple integrals](../../CatLib/FusionRing/Analysis/TripleTest.lean) and [irreducible matrix coefficients](../../CatLib/FusionRing/Analysis/DensityTest.lean) give equivalent tests, including the noncommutative criterion of Proposition 8.3. In the commutative case a full character family gives [Corollary 8.5](../../CatLib/FusionRing/Analysis/Schur.lean). The reader includes the [coefficient bounds](../../CatLib/FusionRing/Analysis/BasedBounds.lean), [self-dual matrix estimates](../../CatLib/FusionRing/Analysis/SelfDualBounds.lean) and the [perfect group test](../../CatLib/Models/FiniteGroupRepresentations/Perfect.lean). The number of dimension-one simple representations is the order of the abelianization.

**§4 and Theorem 6.12.** [Hölder equality](../../CatLib/LinearAlgebra/HolderEquality.lean) includes both endpoints. The spectral condition in 4.1(2) characterizes equality. [Interpolation](../../CatLib/LinearAlgebra/SchattenInterpolation.lean) gives both Hausdorff–Young inequalities. For arbitrary canonical weights the [optimal endpoint](../../CatLib/FusionRing/Analysis/UncertaintyConstant.lean) is `C = maxᵢ dᵢ/wᵢ`. The support product is at least `C⁻²` and the entropy sum for a unit vector is at least `−2 log C`. These bounds and interior Hausdorff–Young have the same nonzero extremizers. [Weights 1 and 1/10](../../CatLib/FusionRing/Analysis/SmallAtoms.lean) attain the corrected bounds and violate the unscaled ones. Even at standard weights the lower bound of Theorem 4.6 [fails at infinity](../../CatLib/FusionRing/Analysis/BiprojectionNorm.lean). The [two-sided estimate](../../CatLib/FusionRing/Analysis/WeightedRegions.lean) uses conjugate exponents in the lower constant. [Theorem 4.11](../../CatLib/FusionRing/Analysis/Renyi.lean) uses logarithmic Rényi entropy. The printed formula without the logarithm fails for a normalized constant function.

**§5, Theorem 6.17 and Remark 6.18.** The [coefficient criterion](../../CatLib/FusionRing/Analysis/Young.lean) gives the exact Young bound. Equality in the trace norm uses positivity. There are [two-point counterexamples](../../CatLib/FusionRing/Analysis/WeightExamples.lean) for signed inputs and for nonstandard weights in the sum-set inequalities. Proposition 5.3 [can fail even with factor four](../../CatLib/FusionRing/Analysis/EndpointExamples.lean). The optimal uniform constant for [Proposition 5.12](../../CatLib/FusionRing/Analysis/RestrictedYoung.lean) is `C`. On the dual, [positivity of the diagonal](../../CatLib/FusionRing/Analysis/PositiveYoung.lean) gives Young with constant one. Dual Schur alone gives constant two in general and [one for a commutative algebra](../../CatLib/FusionRing/Analysis/DualSchurYoung.lean). The [inverse sum-set theorem](../../CatLib/FusionRing/Analysis/InverseSumSet.lean) uses standard weights and nonzero projections. Its [dual form](../../CatLib/FusionRing/Analysis/DualInverseSumSet.lean) requires only dual Schur and nonzero projections.

**Propositions 6.3–6.4 and Theorem 6.5.** A [fusion subalgebra](../../CatLib/FusionRing/Analysis/FusionSubspace.lean) has the inherited Fourier unit, two products and involutions, and can have its own pointwise unit. A biprojection gives a coordinate ideal. [Exact recovery](../../CatLib/FusionRing/Analysis/IntegralInclusion.lean) requires integral coefficients of the included normalized atoms and multiplicative weights on the restriction. The printed proof assumes integrality. For the [cyclic group of order three](../../CatLib/FusionRing/Analysis/EvenSubalgebra.lean) the inversion-invariant functions form a proper fusion subalgebra of full support. There is no bijection even at standard weights with dual Young. The [coordinate-ideal correspondence](../../CatLib/FusionRing/Analysis/FusionSubalgebra.lean) holds with the indicated normalization.

**Question 6.15 and Theorems 6.16 and 6.20.** At `C = 1`, a minimizer is a bishift exactly when [the inverse image of its Fourier range](../../CatLib/FusionRing/Analysis/BishiftCriterion.lean) is supported on atoms with `wᵢ = dᵢ`. This holds for [standard weights](../../CatLib/FusionRing/Analysis/MinimalSupport.lean) and under [dual Schur](../../CatLib/FusionRing/Analysis/SchurBishift.lean), hence under dual Young. The [Hausdorff–Young equality test](../../CatLib/FusionRing/Analysis/EntropyUncertainty.lean) uses the Fourier image and nonzero inputs. In the [Klein group](../../CatLib/FusionRing/Analysis/KleinObstruction.lean), weights `1,1,1,2` give an extremal projection attaining the minimum one which is neither a right shift nor a bishift. This disproves Proposition 6.13 and answers Question 6.15 negatively under Definition 2.13. Other weights there test 6.7, 6.9 and 6.12. A [weighted permutation group](../../CatLib/FusionRing/Analysis/LeftCoset.lean) separates left and right shifts in Corollary 6.14.

**Theorem 6.19.** For nonzero inputs with dual Young, [equality at all exponents](../../CatLib/FusionRing/Analysis/YoungBishift.lean) requires bishifts with the initial projection of the first Fourier image equal to the final projection of the second. For standard weights one interior equality suffices. A [permutation group](../../CatLib/FusionRing/Analysis/GroupShifts.lean) disproves the test using two final projections. A [weighted Klein group](../../CatLib/FusionRing/Analysis/YoungExamples.lean) with dual Young separates interior equality from equality at all exponents.

**§7, Proposition 3.3 and Proposition 5.18.** [Quantum Schur positivity](../../CatLib/TensorCategory/Condensation/SchurProduct.lean) holds for endomorphisms. Preservation of nonzero positive inputs holds under connectedness and [can fail without it](../../CatLib/TensorCategory/Condensation/CoordinateQSystem.lean). With commuting endomorphisms, [canonicity](../../CatLib/TensorCategory/Condensation/SchurCanonical.lean) requires an isometric unit. The [Longo–Rehren construction](../../CatLib/FusionCategory/LongoRehren/Grothendieck.lean) realizes the Grothendieck pair of every unitary fusion category in the sense of Definition 7.3. The [fourth-root factors on page 25](../../CatLib/FusionCategory/LongoRehren/Normalization.lean) give a canonical pair only in global dimension one before gauge normalization. [Compression](../../CatLib/TensorCategory/Condensation/SchurDiagonal.lean) gives the positive diagonal and both Young bounds for every such model. Failure of the [dual Schur test](../../CatLib/FusionCategory/Obstruction/UnitarySchur.lean) now obstructs any unitary fusion categorification. The analytic construction of the planar algebra of a subfactor in Theorem 2.24 and the classification sections are outside these proofs.

<a id="p37"></a>

### 37 · Pavel Etingof, Dmitri Nikshych and Victor Ostrik, [On a necessary condition for unitary categorification of fusion rings](https://arxiv.org/abs/2102.13239v2) (2021)

[Lean reader](../../papers/P20210226_Etingof_Nikshych_Ostrik_UnitaryCategorification/Main.lean)

**Proposition 2.1 and §3.** The [multiplicity bounds](../../CatLib/FusionRing/Analysis/BasedBounds.lean) hold for unital based rings. [Schur orthogonality](../../CatLib/FusionRing/Codegree/Orthogonality.lean) includes mixed coefficients for inequivalent irreducibles. The formal codegree of a complex irreducible is [positive](../../CatLib/FusionRing/Codegree/Positive.lean). In a spherical fusion category, the [central formula](../../CatLib/FusionCategory/Center/CentralOrthogonality.lean) gives positive dimension for every simple central object containing the unit and the orthogonality relation of Corollary 3.3.

**Theorem 4.1 and Example 4.2.** In any unitary fusion category the [matrix-coefficient inequality](../../CatLib/FusionCategory/Obstruction/MatrixSchur.lean) holds for arbitrary finite families of star representations. The proof realizes positive functionals using the [unitary center](../../CatLib/FusionCategory/Unitarity/CentralRows.lean) and takes their tensor products. This proves [part (ii)](../../CatLib/FusionCategory/Obstruction/UnitarySchur.lean) for characters even on noncommutative rings. The [one- and two-factor cases](../../CatLib/FusionRing/Analysis/SmallMoments.lean) need no categorification. The separate [braided pseudo-unitary argument](../../CatLib/FusionCategory/Obstruction/HigherSchur.lean) still applies under its own hypotheses.

**Proposition 4.3 and Corollaries 4.4–4.5.** The unit multiplicity spaces have a perfect composition pairing. Tensoring and [projecting to central maps](../../CatLib/FusionCategory/Center/CentralWord.lean) gives φ and ψ. The dimension-weighted moment is the global dimension times their pairing. Transfer acts on maps **to** the unit, so the [trace formula](../../CatLib/FusionCategory/Center/SphericalMoment.lean) uses the transpose composite φ*ψ. The matrix coefficient itself is the paper’s closed crossing. The [one-dimensional specialization](../../CatLib/FusionCategory/Center/SphericalCharacter.lean) works for every ring character. With a commutative ring, [Remark 4.6](../../CatLib/FusionCategory/Isaacs/DualProduct.lean) gives the recursion and the product in the normalized character basis of a commutative Frobenius algebra.

**§5.** A [central lift](../../CatLib/FusionCategory/Isaacs/Ribbon.lean) of a simple suffices for its Isaacs integrality, giving Proposition 5.2 for every ribbon fusion category. In the commutative case the [Frobenius bound](../../CatLib/FusionCategory/Isaacs/Frobenius.lean) holds for every rational `s ≥ 1/2`. [Theorem 5.5](../../CatLib/FusionCategory/Isaacs/IntegralMoments.lean) characterizes the Isaacs property by the normalized joint moments. Testing one row against the pivotal character and a repeated character suffices. Theorem 5.7 gives the strong property for [modular categories](../../CatLib/FusionCategory/Isaacs/Modular.lean) and [complex representations of finite groups](../../CatLib/FusionCategory/Isaacs/Group.lean). With [ordinary dimensions](../../CatLib/FusionCategory/Isaacs/Ordinary.lean), equation (5.1) counts ordered tuples with product one. For a general spherical pivot the product changes by the corresponding central element to the power of the arity minus two. The general conjecture and open question in §5 remain outside these theorems.

<a id="p38"></a>

### 38 · A. A. Davydov, [Twisting of monoidal structures](https://arxiv.org/abs/q-alg/9703001v1) (1997)

[Lean reader](../../papers/P1997_Davydov_TwistingMonoidalStructures/Main.lean)

**§5, Proposition 4 in degrees two and three.** The [tensorator](../../CatLib/FusionCategory/Deformation/FunctorInfinitesimal.lean) and [associator](../../CatLib/FusionCategory/Deformation/InfinitesimalAssociator.lean) versions of `classEquiv` identify first-order deformations modulo gauge with `H²(F)` and `H³(C)` respectively. They work over a commutative coefficient ring. The gauge transformations reduce to the identity over the undeformed base. The two Lean equivalences are bijections on gauge classes. They do not assert linearity for a separately defined tangent space. Higher degrees and the full nonabelian cohomology construction are beyond these two comparisons.
