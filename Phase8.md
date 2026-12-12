# Rigidity, finiteness and categorification obstructions

## Targets and dependency graph

The goals below distinguish infinitesimal rigidity from finiteness up to equivalence. Unless specified otherwise the categorical inputs are fusion categories over an algebraically closed field of characteristic zero and functors are linear strong monoidal functors.

1. **Deformations.** Central induction and the relative center of `F : C ⥤ D` give a relative injective resolution. Applying `Hom(P,−)` gives Davydov–Yetter cohomology. A splitting in `Z(C)` gives `Hⁿ_DY(F) = 0` for `n > 0`. The identity functor and a general tensor functor yield the two forms of cohomological Ocneanu rigidity.
2. **Finiteness.** For fixed fusion rules, count linear tensor equivalence classes of realizations. For fixed source and target count monoidal natural isomorphism classes of tensor functors. Bounds on the images of simples control the underlying linear functors. Passing from vanishing tangent classes to finiteness of orbits requires a separate argument.
3. **Divisibility.** A fusion subcategory `D ⊆ C` has algebraic integer index `FPdim(C) / FPdim(D)`. For a complex spherical fusion category, Cauchy's theorem compares the prime ideals dividing the spherical global dimension and the Frobenius–Schur exponent in the cyclotomic integer ring of the exponent.
4. **Rank.** For any bound on the rank, there are finitely many complex modular categories up to linear ribbon equivalence. A conductor bound and categorical Cauchy place the normalized dimension rows in one unit equation per rank. Its finite solution set bounds the fusion rules, so Ocneanu finiteness applies.
5. **Analytic tests.** The fusion algebra and the weighted function algebra are related by a Fourier transform. Positivity of the dual convolution is necessary for a unitary categorification. Negative tests must apply to categories realizing the input rules.
6. **Reduction.** Good reduction at `p` requires a common integral form with matching fusion rules, semisimple rigid special fiber and the prescribed geometric generic fiber. For group-theoretical fusion categories the predicted good primes are precisely those dividing no simple FP dimension.

## Verified statements and their scope

Import [CatLib.Rigidity](CatLib/Rigidity.lean) for the development. The readers cover [deformations](results/Finiteness/DavydovYetter.lean), [Ocneanu finiteness](results/Finiteness/OcneanuFiniteness.lean), [modular rank-finiteness](results/Finiteness/ModularRankFiniteness.lean), [divisibility](results/Finiteness/RigidityAndFiniteness.lean) and [categorification obstructions](results/Finiteness/CategorificationObstructions.lean). Run `lake build` for the library and readers. Each linked standalone client can be checked separately, for example with `lake env lean Tests/Categorifications.lean`.

### Rigidity and divisibility

- [Davydov–Yetter cohomology](Tests/DavydovYetter.lean) uses the relative Ext model. For a tensor functor `F`, write `U : Z(F) ⥤ D` and let `A` be the image of the coinduced central unit. Starting from `Q`, iterate `X ↦ X ⊗ A` and insert the coaugmentation with alternating signs. The terms after `Q` are relatively injective for right-dualizable `Q`. A contraction after applying `U` works in any characteristic. Applying `Hom(P,−)` to the resolution gives a cochain complex of modules. In characteristic zero the augmented resolution contracts already in `Z(F)`. Theorems `DavydovYetter.ocneanu_withCoefficients` and `ocneanuRigidity` give vanishing in every positive degree, with explicit primitives.
- [Categorical Lagrange](Tests/CategoricalLagrange.lean) constructs `S.indexObject : Center C` of underlying dimension `FPdim(C) / FPdim(S)`. This index is an algebraic integer, equal to one exactly for the whole category and at least two for a proper subcategory. The theorem `categoricalLagrange` takes a fully faithful linear tensor functor.
- [Categorical Cauchy](Tests/CategoricalCauchy.lean) uses `N = FSexp(C)`, defined as the order of the canonical twist in the spherical center. For a spherical complex fusion category and each prime ideal `P` of the integers in `ℚ(ζ_N)`, `categoricalCauchy_cyclotomic` proves `dim(C) ∈ P ↔ N ∈ P`. The proof combines the prime part of the congruence representation with regular indicators. Neither divisibility theorem requires a braiding on the input category.

### Phase 8A — Deformation theory and Ocneanu finiteness

**[Fixed based ring](Tests/Categorifications.lean).** For a finite based ring `B` and an algebraically closed field `k` of characteristic zero, `Categorification.finite_categorifications` proves `Finite (Quotient (realizationSetoid B k))`. An object of this quotient is represented by an actual fusion category admitting a based identification `K₀(C) ≃ B`. Its equivalences are linear monoidal equivalences. The marked theorem `finite_based_classes` retains the identification of simples. The family theorem `finite_family` selects representatives from the input family, including when that family is empty.

The main implications are as follows.

```text
relative central induction → evaluation in each variable → cochain comparison
central splitting → averaging → H²(F) = 0 and H³(C) = 0 → formal rigidity
fixed based ring → multiplicity spaces → pentagon variety and vertex gauge group
H³(C) = 0 → normalized gauge lifts → open fusion orbits → finite categorifications
positive K₀ maps → finite underlying functors
H²(F) = 0 → finite tensorator classes
finite underlying functors + finite tensorator classes → finite tensor functors
bounded module tables + finite tensor functors → finite module categories
```

1. **[Cochain comparison](Tests/ConventionalComplex.lean).** For a linear tensor functor `F : C ⥤ D`, a fusion source and a Hom-finite linear monoidal target suffice. For `A,B ∈ Z(F)` with `B` right-dualizable, `DavydovYetter.Multilinear.comparisonIso` compares the relative resolution to multivariable natural families. The comparison evaluates one end factor per argument. [The face identities](Tests/MultilinearFaces.lean) give the two coefficient crossings and the alternating adjacent products. The theorem `d_apply` computes this differential on every cochain. The resulting `cohomologyEquiv` works without characteristic zero. A universe lift accommodates categories with large object types and small Hom spaces.
2. **[Deformations of functors](Tests/FunctorDeformation.lean) and [associators](Tests/AssociatorDeformation.lean).** The first-order classifications are `TensorDeformation.classEquiv` and `AssociatorDeformation.classEquiv`. The low-degree cochains use the tensorator and associator as coordinates. Differentiating the coherence equations yields cocycles. Changes of basis reducing to the identity act by coboundaries. [Degree two](Tests/SecondVanishing.lean) and [degree three](Tests/ThirdVanishing.lean) admit explicit primitives by averaging the last variable. Successive gauge corrections give formal trivializations.
3. **[Reconstruction](Tests/AssociatorVariety.lean).** The based multiplication coefficients specify multiplicity spaces. The coordinate ring represents normalized pentagons with forward and inverse matrices, and the gauge algebra represents invertible vertex basis changes. `Categorification.associatorEquivalence` compares the graded realization to the input category. The [tangent calculation](Tests/RecouplingTangent.lean) normalizes the primitive on unit vertices, so its matrix gauge stays in the specified group.
4. **[Open orbits](Tests/OpenGauge.lean).** A [surjective orbit differential](Tests/RigidOrbits.lean) lifts formal parameters over complete augmented algebras. The orbit ideal lies in every power of the point ideal and is a minimal prime. Chevalley's theorem and rational lifting give a nonempty open in the orbit. Translating it proves openness in the entire normalized pentagon variety. Every fusion point meets this criterion. The [fusion locus](Tests/AssociatorLocus.lean) is open and its finitely many orbits are relatively closed.
5. **[Tensor functors](Tests/TensorFunctors.lean).** There are finitely many [effective unital maps on Grothendieck rings](Tests/GrothendieckFiniteness.lean). Their restriction matrices determine the underlying linear functors up to isomorphism. The [quadratic tensorator equations](Tests/Tensorators.lean) use the algebraic group of units of `End(F)`. Theorem `finite_tensorFunctors` selects a finite subfamily up to **monoidal** natural isomorphism.
6. **Further structures.** [Fiber functors](Tests/FiberFunctors.lean) are treated as functors to `ModuleCat k` with finite-dimensional values. Pivotal structures number at most the rank. For [indecomposable semisimple module categories](Tests/ModuleCategories.lean), bounded action tables and comparison of linear endofunctor models give `SemisimpleModuleModel.finite_classes` up to module equivalence.

The fixed-ring construction uses `k : Type`, finite labels in `Type` and `Category.{0} C` with objects in arbitrary `Type u`. The module-category model takes its Hom universe to be the field universe. The tensor-functor theorem allows arbitrary object and Hom universes. The results address fusion categories. The multifusion extension in ENO Theorem 2.30 is a further generalization.

### Phase 8B — Modular rank-finiteness

**[Rank-finiteness](Tests/UnrestrictedModularRank.lean).** For each `n : ℕ`, [`ModularRankModel.finite`](CatLib/FusionCategory/Finiteness/RankFiniteness.lean) proves `Finite (Quotient (ModularRankModel.ribbonSetoid n))`. The equivalence relation forgets the numbering of the simples and preserves the complex linear tensor structure, braiding and twist. The theorem requires neither weak integrality nor pseudo-unitarity.

```text
rank → twist conductor and finite prime support → finitely generated group Γ
categorical Cauchy → positive dimension rows in Γ with sum one
unit equation theorem → finite rows → bounded fusion tables
Ocneanu finiteness + transport of braidings and twists → finite ribbon classes
```

1. **[Arithmetic of the rows](Tests/RankArithmetic.lean).** At fixed rank the weights `|dᵢ|² / ∑ⱼ |dⱼ|²` lie in a single finitely generated subgroup of the units of a cyclotomic field. Positivity excludes nonempty vanishing subsums. [`finite_properUnitSolutions`](CatLib/NumberTheory/UnitEquationFiniteness.lean) applies the several-variable unit equation theorem to an arbitrary finitely generated subgroup of a number field's units. The [upstream Lean sources and compatibility notes](vendor/SubspaceTheorems/README.md) are included for reproducible builds.
2. **[Dimensions and fusion tables](Tests/BoundedModularRank.lean).** The Perron entry of the row is `1 / FPdim(C)`. This gives a uniform dimension bound and finitely many possible global FP dimensions for all ranks `n ≤ N`, with arbitrary object and Hom universes. The field norm also bounds fusion coefficients. The theorem `ModularRankModel.uniform_exponent` gives a uniform power of the rank conductor clearing the denominator of `1 / dim(C)`.
3. **[Ribbon equivalence](Tests/ModularFiniteness.lean).** At each table, transport of braidings and twists refines finitely many tensor classes to finitely many ribbon classes. For any family of ranks at most `N`, `finite_modular_family_of_rank_le` selects a finite set of representatives within that family. As in the fixed-ring theorem, the categorical quotients allow arbitrary object universes and use `Category.{0}`.

There are also independent proofs for [weakly integral categories](Tests/ModularFiniteness.lean) and [rank at most three](Tests/SmallRankFiniteness.lean). An [alternative reduction via hyperplane covers](Tests/RankSubspaces.lean) takes the explicit hypothesis `rankSubspaceEstimate n`. The main theorem uses the proved unit equation theorem directly.

### Other finiteness results

- [Tensor functors and pointed categorifications](Tests/Finiteness.lean) give a finite list of underlying linear functors for any fixed fusion source and target. When the source is pointed, `finite_tensorFunctors_of_pointed` gives representatives up to monoidal natural isomorphism. A torsion gauge bounds the defects of ordinary comparisons. Likewise, `finite_pointed_categorifications` covers the realizations of `ℤ[G]` by a finite family of graded tensor categories indexed by `H³(G,kˣ)`.
- [Monoidal comparisons](Tests/MonoidalTransformations.lean) prove linear independence of distinct monoidal natural transformations into a strong monoidal functor. For two fixed linear tensor functors the number of such transformations is bounded by `∑ᵢ dim Hom(F(Sᵢ),G(Sᵢ))`. This also applies to nonpointed categories.
- [Braidings and pointed rank-finiteness](Tests/PointedRank.lean) show that the half-braidings on a simple object, braidings on a fixed fusion category, and ribbon structures for a given braiding are finite sets. These results work over algebraically closed fields in arbitrary characteristic. Varying the group law and cocycle class, `PointedRank.finite_pointed_ribbon_of_rank` covers all pointed ribbon categories of rank `n` by a finite list up to linear braided equivalence preserving the twist.
- [Modular data at fixed rank](Tests/ModularRank.lean) bounds the order of every complex modular twist by a common multiple depending only on the rank. For weakly integral modular categories the squared simple FP dimensions divide the global FP dimension. This gives a unit-fraction equation, a uniform dimension bound and a finite set of fusion tables at each rank.

### Analytic and arithmetic obstructions

- [Fusion bialgebras and Schur tests](Tests/Schur.lean) construct the Fourier transform `F(f) = ∑ᵢ dᵢ fᵢ bᵢ` of a unital based ring, with `dᵢ = FPdim(bᵢ)`. The Plancherel identity holds, and the formula for dual convolution is `(x ⋆ y)ᵢ = xᵢ yᵢ / dᵢ`. Positivity uses squares `x* x`. For a full character table, dual Schur positivity is equivalent to nonnegativity of the triple-character sums. Higher character inequalities follow for every length at least two. The categorical argument via the center proves necessity for pseudo-unitary braided realizations, including unitary ribbon realizations.
- [Pointed reduction](Tests/PointedReduction.lean) gives one integral associator and actual pointed fusion categories in each residue characteristic, with comparison of their groups of simple objects. Every prime works.
- [Rigid recoupling models](Tests/RecouplingReduction.lean) allow arbitrary finite multiplicity slots. A model over a finitely generated coefficient ring specializes the two associator matrices and the unit vacuum entries. Both field fibers give fusion categories with the same numbered table. For a category with such a presentation only finitely many primes are bad. In a weakly integral complex fusion category a good prime cannot divide any simple squared FP dimension. Morita invariance of integrality gives the necessary simple-dimension test for group-theoretical categories.
- [Valuation models](Tests/ValuationReduction.lean) give the equivalent criterion that the same recoupling and duality data descend to a valuation subring `V ⊆ k` of residue characteristic `p`. Theorem `HasRecouplingReduction.valuation_fiber` constructs the fusion category over the algebraic closure of the residue field and compares the numbered tables.
- [Tambara–Yamagami reduction](Tests/TambaraYamagamiReduction.lean) proves `HasRecouplingReduction ℂ (Category χ τ) p ↔ ¬ p ∣ Fintype.card A`. The denominator argument uses the standard presentation, while the norm obstruction holds for every presentation. In particular, `2` is good when `|A|` is odd.

## Remaining dependencies

1. The Schur obstruction for an arbitrary unbraided unitary fusion category still requires a categorical positivity argument for higher-dimensional representation coefficients.
2. The common-ring reduction predicate uses a linear tensor equivalence in characteristic zero and a rigid special fiber. Connecting the new recoupling presentations to an integral form, comparison with lifting along a prescribed p-adic embedding and sufficiency of the simple-dimension test for all group-theoretical categories remain to be proved.

## References

- Etingof, Nikshych and Ostrik, [On fusion categories](https://arxiv.org/abs/math/0203060), §§2, 7–9.
- Gainutdinov, Haferkamp and Schweigert, [Davydov–Yetter cohomology, comonads and Ocneanu rigidity](https://arxiv.org/abs/1910.06094), §3.
- Faitg, Gainutdinov and Schweigert, [Davydov–Yetter cohomology and relative homological algebra](https://arxiv.org/abs/2202.12287), §§2 and 4.
- Bruillard, Ng, Rowell and Wang, [Rank-finiteness for modular categories](https://arxiv.org/abs/1310.7050), §3.
- Ralf Stephan, [Subspace Theorems, the several-variable unit equation](https://github.com/rwst/Subspace-Theorems/blob/e345643c2531c6902c38d316c3490f5b55b182cc/DiophantineApproximation/UnitEquationSeveral.lean#L489).
- Evertse, [The Subspace Theorem](https://pub.math.leidenuniv.nl/~evertsejh/dio2011-subspace.pdf), for the number-theoretic input.
- Liu, Palcoux and Wu, [Fusion bialgebras and Fourier analysis](https://arxiv.org/abs/1910.12059), §§2 and 8.
- Etingof, Nikshych and Ostrik, [On a necessary condition for unitary categorification of fusion rings](https://arxiv.org/abs/2102.13239), Theorem 4.1.
- Etingof and Gelaki, [Reductions of tensor categories modulo primes](https://arxiv.org/abs/1102.2517), §§2–3.
