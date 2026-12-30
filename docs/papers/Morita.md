# 14–26 · Module categories, centers and condensation

[Paper catalog](../../papers/README.md) · [Standalone applications and axiom checks](../../Tests/InfluentialMorita.lean)

Write `C_A` for right modules over `A`, `C_A⁰` for local modules, and `Z(C)`
for the braided center. The theorem numbers refer to the linked versions.

A useful classification question is whether two presentations describe the same category. Internal endomorphism algebras supply presentations, the full center survives Morita equivalence, and local modules reduce a nondegenerate category within its Witt class. For twisted doubles, subgroup data make both subcategories and condensable algebras accessible.

Unless otherwise specified, the statements below concern fusion categories over an algebraically closed field of characteristic zero. Write `Z(C)` for the Drinfeld center, `C_A` for right modules, `C_A⁰` for local right modules and `E′` for the Müger centralizer. A connected étale algebra is commutative and separable with `dim Hom(𝟙,A) = 1`. A nondegenerate braiding has trivial Müger center. The Lean statements give the precise universe bounds, including matching Hom universes in 14–15. Dates on preprints refer to the versions linked.

## Dependencies

The diagram gives the mathematical prerequisites. Different proofs can use the same ingredients. For instance, the local center equivalence in 18 uses full faithfulness and equality of global Frobenius–Perron dimensions.

```mermaid
flowchart TD
  I["Internal Hom and algebra modules"] --> O["14 · Connected presentations"]
  I --> D["15 · Balanced products and exactness"]
  I --> F["16 · Morita invariance of the full center"]
  C["Central induction and nondegeneracy of Z(C)"] --> M["17 · Spherical centers"]
  C --> F
  C --> S["18 · Central descent"]
  L["Local modules and their dimensions"] --> S
  L --> K["19 · Modular local modules"]
  L --> W["20 · Witt reduction and cancellation"]
  W --> SW["21 · Extension to super vector spaces"]
  T["Tannakian embeddings and de-equivariantization"] --> P["22 · Pointed centers"]
  T --> G["23 · Neutral center"]
  P --> Q["24 · Subcategories of twisted doubles"]
  P --> A["25 · Étale algebras in pointed centers"]
  F --> A
  K --> B["26 · Condensed bulk and wall"]
  L --> B
```

## Modules and Morita invariants

<a id="p14"></a>
### 14 · Viktor Ostrik, [Module categories, weak Hopf algebras and modular invariants](https://arxiv.org/abs/math/0111139v1) (2001)

[Lean reader](../../papers/P2001_Ostrik_ModuleCategories/Main.lean)

**§3.3, Theorem 1, fusion case.** A nonzero semisimple module category is indecomposable exactly when it is linearly module equivalent to `C_A` for a connected separable algebra. Choosing a simple `i` gives `A = [i,i]` and the functor `m ↦ [i,m]`. This replaces a search for module actions by an algebra problem in the original category.

[`reconstructionFromSimple`](../../CatLib/FusionCategory/SimpleModuleGenerator.lean) builds the equivalence. The new [`indecomposable_iff_connected_presentation`](../../CatLib/FusionCategory/IndecomposablePresentation.lean) constructs the internal Homs, proves separability and connectedness, and derives the converse using the simple regular module. The hypothesis `Nonempty (SimpleClass M)` excludes the zero category. Weak Hopf reconstruction is separate.

**Application to complex SU(2).** At positive level `k`, the [spin-½ graphs](../../CatLib/Models/SlTwo/ModuleClassification.lean) of nonzero indecomposable finite semisimple module categories are exactly the ADE diagrams of Coxeter number `k+2`. Two module categories are equivalent precisely when their unrooted graphs are isomorphic. At a fixed level, counting vertices suffices. The [classification by rank](../../CatLib/Models/SlTwo/ModuleClasses.lean) uses a quotient of small models. A right module presentation places any such category in this quotient, independently of the presentation.

The [classification on the principal tilting quotient](../../CatLib/Models/SlTwo/QuantumModuleClasses.lean) uses the standard quantum module as generator. The [product criterion](../../CatLib/Models/SlTwo/QuantumModuleProducts.lean) also expresses indecomposability by excluding nontrivial products of module categories.

<a id="p15"></a>
### 15 · Christopher L. Douglas, Christopher Schommer-Pries and Noah Snyder, [The balanced tensor product of module categories](https://arxiv.org/abs/1406.4204v3) (2018)

[Lean reader](../../papers/P2018_Douglas_SchommerPries_Snyder_BalancedTensorProduct/Main.lean)

**Theorem 3.3 (1)–(4).** Let `C` be a finite multitensor category over a field and let `M` and `N` be finite right and left module categories. For both bilinear actions assume right exactness in the `C` variable. Rigidity gives the remaining exactness by [Corollary 2.26](../../CatLib/TensorCategory/Module/BalancedRightExact.lean). Neither semisimplicity nor projectivity of the action is required.

1. [The finite balanced product](../../CatLib/TensorCategory/Module/FiniteRelativeDeligne.lean) exists. The comparison equivalence transfers finiteness to any realization in the same universes.
2. For presentations by left `A`-modules and right `B`-modules, the [bimodule model](../../CatLib/TensorCategory/Module/RelativeDeligneAlgebra.lean) sends a pair to the tensor product of the underlying objects with its two induced actions.
3. The pairing is [exact in each variable](../../CatLib/TensorCategory/Module/RelativeDeligneExact.lean). The [linear Hom formula](../../CatLib/TensorCategory/Module/RelativeDeligneHom.lean) identifies maps from `m ⊠ n` to `p ⊠ q` with maps from `𝟙` to `[m,p] ⊗ [n,q]` in `C`. The proof lifts the orbit adjunction to left modules. The right module internal Hom is computed over the reversed tensor category, which fixes the order of the factors. `exists_exteriorHom_of_rightExact` constructs both representatives. `exteriorHomLinearEquiv` handles any choices.
4. [Exact module functors induce an exact functor](../../CatLib/TensorCategory/Module/RelativeDeligneAdjunction.lean). Their left adjoints carry module structures by rigidity. The induced unit and counit satisfy the triangles on exterior pairs, which detect transformations of right exact linear functors. Thus the induced functor preserves finite limits as well as the finite colimits built into the universal lift.

<a id="p16"></a>
### 16 · Alexei Davydov, [Centre of an algebra](https://arxiv.org/abs/0908.1250v2) (2010)

[Lean reader](../../papers/P2010_Davydov_CentreOfAnAlgebra/Main.lean)

**Proposition 4.1 and Corollary 6.3.** The full center represents central maps to `A` and carries a commutative algebra structure in `Z(C)`. A module equivalence `C_A ≃ C_B` induces an algebra isomorphism between the full centers. This lets one compare different algebras presenting the same action.

[`FullCenter.ofFusion`](../../CatLib/FusionCategory/Center/FullCenter.lean) uses central induction and an equalizer over an algebraically closed field. [`moritaAlgebraIso` and `algebraIso_of_morita`](../../CatLib/TensorCategory/Module/FullCenterMorita.lean) apply in monoidal categories with the indicated full centers. The bimodule version requires coequalizers and preservation of the specified colimits by tensoring.

## Centers, local modules and Witt equivalence

<a id="p17"></a>
### 17 · Michael Müger, [From subfactors to categories and topology II. The quantum double of tensor categories and subfactors](https://arxiv.org/abs/math/0111205v1) (2001)

[Lean reader](../../papers/P2001_Muger_QuantumDouble/Main.lean)

**Theorem 1.2.** Over any algebraically closed field, let `C` be a spherical fusion category of nonzero categorical dimension `D`. [`modularCenterOfNonzero` and `quantumDouble`](../../CatLib/FusionCategory/Center/NonzeroDimension.lean) construct the modular structure on its Drinfeld center and prove that the dimension is `D²` and both Gauss sums are `D`. The input need not be braided.

The [dimension criterion](../../CatLib/FusionCategory/Center/Maschke.lean) gives semisimplicity first for the center, then for the double center by the [square formula](../../CatLib/FusionCategory/Center/PivotalDimensionSquare.lean). This suffices for the [S-matrix argument](../../CatLib/Modular/NondegenerateSMatrix.lean) in arbitrary characteristic. The [inverse twist moment](../../CatLib/FusionCategory/Center/PivotalFirstIndicator.lean) computes the negative Gauss sum. Their [product](../../CatLib/Modular/AlgebraicGaussSums.lean) is `D²`, so cancellation gives the positive sum. The earlier [complex proof](../../CatLib/FusionCategory/Center/NegativeGaussSum.lean) also obtains one sign by conjugating the other.

<a id="p18"></a>
### 18 · Peter Schauenburg, [The monoidal center construction and bimodules](https://doi.org/10.1016/S0022-4049%2800%2900040-2) (2001)

[Lean reader](../../papers/P2001_Schauenburg_MonoidalCenterAndBimodules/Main.lean)

**Bimodules.** For an arbitrary algebra `A`, [induction](../../CatLib/TensorCategory/Center/Bimodule/Functor.lean) takes `Z` to `Z ⊗ A` with its free right action and uses the inverse half-braiding for the left action. Its [braided tensor structure](../../CatLib/TensorCategory/Center/Bimodule/Braided.lean) uses the ordinary balanced tensor product of internal bimodules. This construction assumes coequalizers and separate preservation of small colimits by tensoring.

[Descent](../../CatLib/TensorCategory/Center/Bimodule/Equivalence.lean) gives a braided equivalence `Z(C) ≃ Z(ₐCₐ)`. Testing the crossing on free bimodules recovers a [coaction](../../CatLib/TensorCategory/Center/Bimodule/Coaction.lean). The inverse takes its [coinvariants](../../CatLib/TensorCategory/Center/Bimodule/Coinvariants.lean), the equalizer of the coaction and unit insertion. On morphisms it restricts the underlying map. The precise hypotheses for this proof are as follows.

* Assume equalizers. Faithful flatness on each side means the two tensor translations by `A` preserve equalizers and reflect isomorphisms. This suffices for full faithfulness.
* For the hexagon, `X ⊗ Y → X ⊗ (A ⊗ Y)` inserting the unit must be monic. This holds when the unit splits, when left tensoring preserves monomorphisms, or in a braided base. It also suffices to [test on covers](../../CatLib/TensorCategory/Center/Bimodule/Covers.lean) by requiring monicity for every `Y` and a class of `X` mapping epimorphically onto all objects.
* In a [braided base](../../CatLib/TensorCategory/Center/Bimodule/Central.lean), or for an [algebra in the center](../../CatLib/TensorCategory/Center/Bimodule/CentralAlgebra.lean), left faithful flatness alone suffices. Neither result requires commutativity.

In an [abelian rigid category with simple tensor unit](../../CatLib/TensorCategory/Center/Bimodule/Rigid.lean), any nonzero algebra works. The [linear version](../../CatLib/TensorCategory/Center/Bimodule/Linear.lean) uses the scalar action on bimodule maps computed on carriers. The [journal abstract](https://www.sciencedirect.com/science/article/pii/S0022404900000402) names faithful flatness without listing all the auxiliary hypotheses. The assumptions above describe the Lean proof.

**§4.** Let `C` be cocomplete with tensor product preserving colimits separately in both arguments. For **any commutative algebra** `A` in `Z(C)`, [Schauenburg’s equivalence](../../CatLib/TensorCategory/Center/Schauenburg/CentralAlgebra.lean) identifies `Z(C_A)` with the braided category `Z(C)⁰_A` of local modules. The half-braiding of `A` supplies the left action used for the relative product in `C_A`. The base need not be braided. The forgetful functor from the center [creates colimits](../../CatLib/FusionCategory/Center/ColimitCreation.lean) of each shape preserved by tensoring on both sides.

The [comparison](../../CatLib/TensorCategory/Center/Schauenburg/Equivalence.lean) keeps the carrier, action and morphisms. It tests crossings on free modules. On pure tensors the recovered half-braiding induces the original crossing through the balancing quotient. The [unit and tensor formulas](../../CatLib/TensorCategory/Center/Schauenburg/TensorFormula.lean) identify the two existing tensor products. The [rigid version](../../CatLib/TensorCategory/Center/Schauenburg/Rigid.lean) only needs coequalizers in the base. It includes [DMNO, Theorem 3.20](https://arxiv.org/pdf/1009.2117#page=13). The comparison [preserves linearity](../../CatLib/TensorCategory/Center/Schauenburg/Linear.lean) over a commutative semiring.

**Corollary 4.5.** In a braided base let `A⁺ = (A, β_{A,−})`. For every commutative algebra the [positive descent functor](../../CatLib/TensorCategory/Center/Schauenburg/Positive.lean) gives the reverse equivalence. An explicit preimage proves essential surjectivity using only the base coequalizers and tensor preservation. The earlier [dimension proof](../../CatLib/FusionCategory/Center/LocalDescent.lean) applies to connected étale algebras in braided fusion categories.

<a id="p19"></a>
### 19 · Alexander Kirillov Jr. and Viktor Ostrik, [On a q-analog of the McKay correspondence and the ADE classification of sl₂ conformal field theories](https://arxiv.org/abs/math/0101219v3) (2001)

[Lean reader](../../papers/P2001_Kirillov_Ostrik_McKayCorrespondence/Main.lean)

**Theorems 4.1 and 4.5.** [`branching_of_rigid`](../../CatLib/FusionCategory/Center/BranchNormalization.lean) starts with a complex modular ribbon fusion category, a connected commutative algebra with trivial twist, a perfect pairing `ε ∘ μ` and nonzero categorical dimension as in Definition 1.11. [`etale_of_rigid`](../../CatLib/FusionCategory/Center/Branching.lean) derives separability. The proof uses right modules, with the transpose of the restriction matrix identified with the local coefficients of free induction by adjunction.

For `Bᵢⱼ = dim Hom(i,U(j))`, the [trace on nonlocal simples](../../CatLib/FusionCategory/LocalModuleTwistTrace.lean) vanishes. Applying the free–forgetful adjunction gives [the branching identities](../../CatLib/FusionCategory/LocalModuleSMatrix.lean) `T B = B T₀` and `S B = dim(A) B S₀`. The [dimension index](../../CatLib/FusionCategory/Dimension/CondensationIndex.lean) identifies `dim(A)` with the ratio of the ambient global dimension to that of all right modules. Over the complex numbers this proves total positivity even when some simple dimensions are negative.

Over an algebraically closed field of characteristic zero, [both Gauss sums](../../CatLib/FusionCategory/LocalModuleGauss.lean) drop by a factor of `dim(A)` and the global dimension by its square. The [normalized action](../../CatLib/FusionCategory/LocalModuleData.lean) uses positive twists and the dual Hopf link. Every compatible choice of `D, ζ` gives `D₀ = D / dim(A)` and the same `ζ`. Both generators intertwine restriction and projected induction.

**ADE classification.** In the complex SU(2) model at positive level `k`, the [graphs of connected étale algebras](../../CatLib/Models/SlTwo/ExtensionRealization.lean) are exactly the diagrams of Coxeter number `k+2` of type A, even D, E₆ or E₈. Here the vertices index all simple right modules, including the nonlocal ones. E₆ occurs at level 10 and E₈ at level 28. The E₇ module category at level 16 cannot arise from a connected étale algebra. At every level, including zero, the [rank of the right module category](../../CatLib/Models/SlTwo/ExtensionClasses.lean) determines the algebra up to isomorphism.

In the principal quantum model the [E₈ algebra](../../CatLib/Models/SlTwo/QuantumExtensions.lean) has one copy of each of the simple objects of weights 0, 10, 18 and 28. Its twist is trivial for the [ribbon structure transported from the recoupling model](../../CatLib/Models/SlTwo/QuantumRibbon.lean).

<a id="p20"></a>
### 20 · Alexei Davydov, Michael Müger, Dmitri Nikshych and Victor Ostrik, [The Witt group of non-degenerate braided fusion categories](https://arxiv.org/pdf/1009.2117#page=23) (2010 preprint)

[Lean reader](../../papers/P2010_DavydovEtAl_WittGroup/Main.lean)

**§§3.6 and 3.8.** The [condensation guide](../CondensationChains.md) follows étale extensions and quotients. [Corollary 3.24](../../CatLib/FusionCategory/DominantRestriction.lean) realizes every dominant linear braided tensor functor between braided fusion categories over an algebraically closed field of characteristic zero by subgroup restriction up to monoidal natural isomorphism. CatLib fixes the action using only the source, realizes successive restrictions by nested subgroups and constructs a weakly terminal quotient of maximal index. The criterion for maximality used in the proof of Theorem 5.13 also applies to degenerate braidings.

**Proposition 4.8.** The [full center of a module category](../../CatLib/FusionCategory/Center/ModuleFullCenter.lean) represents module natural transformations from central actions to the identity. The [classification bijection](../../CatLib/FusionCategory/Center/FullCenterClassification.lean) identifies nonzero indecomposable semisimple module categories over a fusion category `C`, up to module equivalence, with Lagrangian algebras in `Z(C)`, up to algebra isomorphism. Reconstruction uses the underlying algebra. For surjectivity, restrict the central action to one simple orbit of its right modules.

**Theorem 5.13.** Every Witt class has a completely anisotropic representative, unique up to linear braided equivalence. Its only connected étale algebra is the unit up to isomorphism. This gives a canonical stopping point for successive condensations.

[`Witt.condensation`](../../CatLib/FusionCategory/Witt/Condensation.lean) preserves the class. [`exists_anisotropic_reduction`](../../CatLib/FusionCategory/Witt/Anisotropic.lean) uses a factor of at least four in the drop of global FP dimension at each proper step. [`exists_unique_anisotropic` and `class_eq_iff_stablyEquivalent`](../../CatLib/FusionCategory/Witt/Cancellation.lean) prove uniqueness and characterize class equality by braided equivalence after tensoring each side with a center.

<a id="p21"></a>
### 21 · Alexei Davydov, Dmitri Nikshych and Victor Ostrik, [On the structure of the Witt group of braided fusion categories](https://arxiv.org/abs/1109.5558v1) (2011)

[Lean reader](../../papers/P2011_Davydov_Nikshych_Ostrik_StructureOfWittGroup/Main.lean)

**§4.3, [Theorem 4.13](https://arxiv.org/pdf/1109.5558v1#page=18).** The authors [credit Vladimir Drinfeld](https://arxiv.org/pdf/1109.5558v1#page=2) with the statement. Let `C` be slightly degenerate over ℂ with no nontrivial Tannakian subcategory, and let `E ≃ sVec` be its symmetric center. The [pointed part and the nonpointed s-simple factors](../../CatLib/FusionCategory/SuperWitt/Simple/Factors.lean) generate `C` and determine its class. The proof splits off one factor at a time by [complementary embeddings](../../CatLib/FusionCategory/SuperWitt/Simple/Complement.lean) realizing the [relative Deligne product](../../CatLib/FusionCategory/SuperWitt/RelativeProduct.lean). [`generates_iff`](../../CatLib/FusionCategory/SuperWitt/Simple/CompleteFactors.lean) gives uniqueness as a set of subcategories.

The product over `sVec` in part (2) applies to [subcategories containing `E`](../../CatLib/FusionCategory/SuperWitt/Simple/FactorLattice.lean). For any fusion subcategory `S`, [adjoin `E` and intersect the resulting factors with `S`](../../CatLib/FusionCategory/SuperWitt/Simple/FactorIntervals.lean). If `S` omits the odd line, it is nondegenerate and the [splittings are ordinary Deligne products](../../CatLib/FusionCategory/SuperWitt/Simple/OrdinaryPieces.lean). CatLib also identifies the [whole subcategory lattice](../../CatLib/FusionCategory/SuperWitt/Simple/CompleteFactors.lean). The coordinates are the pointed part of `S` and the factors of `S ⊔ E`. When the first coordinate omits `E`, each selected factor must admit a nondegenerate complement to `E`, which is then unique.

**§5.3, Proposition 5.13.** The assignment `[C] ↦ [C ⊠ sVec]` gives a homomorphism from the ordinary to the super-Witt group. It tracks a class after introducing a transparent fermion. [`SuperWitt.baseChange`](../../CatLib/FusionCategory/SuperWitt/Hom.lean) descends through the group relations using relative products and centers in the [super-Witt presentation](../../CatLib/FusionCategory/SuperWitt/Presentation.lean). Equality in the presentation is equivalent to [stable braided equivalence](../../CatLib/FusionCategory/SuperWitt/Stabilization.lean), to [complementary embeddings in a common relative center](../../CatLib/FusionCategory/SuperWitt/CommonCenter.lean), or to [braided equivalence after a maximal local condensation on each side](../../CatLib/FusionCategory/SuperWitt/CondensationCriterion.lean).

[`baseChange_of_minimalExtension`](../../CatLib/FusionCategory/SuperWitt/MinimalExtension.lean) recovers the class of a slightly degenerate category from a minimal extension. The [Johnson-Freyd–Reutter theorem](../../CatLib/FusionCategory/SuperWitt/ExtensionExistence.lean) now supplies such an extension over ℂ, so the map is surjective and every class has a split representative. Every class above a fixed base is represented by an extension of that very base.

**Proposition 5.14 over ℂ.** The [kernel](../../CatLib/FusionCategory/Fermionic/Kernel.lean) is cyclic of order sixteen. The isomorphism from ℤ/16 sends one to the chosen Ising class. [All nonpointed representatives of dimension four](../../CatLib/FusionCategory/Fermionic/WeakGeneration.lean) generate this same subgroup. The quotient is the super-Witt group. CatLib also proves [surjectivity](../../CatLib/FusionCategory/SuperWitt/LiftTransport.lean) and the [kernel and fiber descriptions](../../CatLib/FusionCategory/Fermionic/FieldKernel.lean) over algebraically closed fields of characteristic zero.

For an additive invariant killing Ising, [evaluate on any minimal extension](../../CatLib/FusionCategory/Fermionic/Descent.lean). The difference of two extensions is an Ising power. To prove additivity, [condense the common diagonal](../../CatLib/FusionCategory/Fermionic/Product.lean) in the product of an extension of the relative product with a reversed extension of its first factor. The result extends the second factor. The relative center extends to the ordinary Drinfeld center. Both the [FP signature](../../CatLib/FusionCategory/Signature/Perron.lean) and the [intrinsic signature](../../CatLib/FusionCategory/Signature/Intrinsic.lean) now use this descent.

**Further consequences over ℂ.** After a single maximal condensation, the [s-simple factors](../../CatLib/FusionCategory/SuperWitt/Simple/UnitaryFactors.lean) detect whether a super-Witt class has a pseudo-unitary representative or a unitary representative. The [two tests](../UnitaryWitt.md) use different hypotheses.

## Finite symmetry, twisted doubles and condensation

<a id="p22"></a>
### 22 · Vladimir Drinfeld, Shlomo Gelaki, Dmitri Nikshych and Victor Ostrik, [On braided fusion categories I](https://arxiv.org/abs/0906.0620v3) (2010)

[Lean reader](../../papers/P2010_DrinfeldEtAl_BraidedFusionCategoriesI/Main.lean)

**Theorem 4.64.** A nondegenerate braided fusion category contains a self-centralizing Tannakian subcategory exactly when it is braided equivalent to `Z(Vec_G^ω)` for a finite group and a 3-cocycle. This detects pointed centers from an internal symmetry. The condition concerns a copy of `Rep(G)` in the ambient category.

[`lagrangianRepresentation_iff_pointedCenter`](../../CatLib/FusionCategory/Witt/PointedCenterCriterion.lean) de-equivariantizes using the regular function algebra, proves pointedness and supplies a cocycle and a linear braided equivalence. The paper's separate construction of the core is outside this result.

<a id="p23"></a>
### 23 · Shlomo Gelaki, Deepak Naidu and Dmitri Nikshych, [Centers of graded fusion categories](https://arxiv.org/abs/0905.3117v1) (2009)

[Lean reader](../../papers/P2009_Gelaki_Naidu_Nikshych_CentersOfGradedFusionCategories/Main.lean)

**Proposition 3.1.** Let `γ` be a faithful grading of a fusion category `C` over an algebraically closed field of characteristic zero. Write `D = C₁` and `R = Z_D(C)`. For `h g = l`, [left multiplication](../../CatLib/FusionCategory/Grading/TranslationEquivalence.lean) identifies `Cₕ` with right `D`-module functors from `Cᵍ` to `Cₗ`. The proof exhibits every such functor as a summand of a translation. Equations (19) and (20) identify the corresponding homogeneous pieces of `R` with bimodule functors between components. [Left](../../CatLib/FusionCategory/Grading/LeftTranslationBimodule.lean) and [right](../../CatLib/FusionCategory/Grading/RightTranslationBimodule.lean) translations are equivalences of `Z(D)`-bimodule categories.

**Lemma 3.2 and Theorem 3.3.** The [grading on the relative center](../../CatLib/FusionCategory/Grading/RelativeDegrees.lean) is faithful. The [tensor action](../../CatLib/FusionCategory/Grading/RelativeTensorators.lean) comes from conjugating maps between restrictions of central objects and passing to retracts. Testing against homogeneous objects determines the [crossed braiding](../../CatLib/FusionCategory/Grading/RelativeBraiding.lean) and proves its two hexagons. Restriction to [the center of the neutral component](../../CatLib/FusionCategory/Grading/NeutralCenterAction.lean) gives the braided action of Remark 3.4.

**Theorem 3.5 and Remark 3.6.** The [linear braided equivalence](../../CatLib/FusionCategory/Grading/RelativeEquivalence.lean) between `Rᴳ` and `Z(C)` uses restriction in one direction and reconstructs the full half-braiding in the other. Equation (1) places the central object on the right of the input. The Lean statement uses the reverse braiding on the Mathlib center to match this convention. The canonical [copy of Rep(G)](../../CatLib/FusionCategory/Grading/RelativeRepresentation.lean) consists precisely of central objects restricting to sums of the unit. On each homogeneous component the comparison recovers the action of the corresponding group element.

**Corollary 3.7.** Given a faithful finite-group grading and its canonical `Rep(G) ⊂ Z(C)`, de-equivariantizing the centralizer gives `(Rep(G)′)_G ≃ᵇʳ Z(C₁)`. This recovers the center of the neutral part of an extension.

[`neutralCarriers_essImage_iff_centralizes`](../../CatLib/FusionCategory/Grading/NeutralDescentDimension.lean) identifies the centralizer via the underlying graded object. [`neutralCenterEquivalence`](../../CatLib/FusionCategory/Grading/NeutralDescentEquivalence.lean) proves the descended functor is a linear braided equivalence.

**Remark 3.8.** The [neutral piece of the relative center](../../CatLib/FusionCategory/Grading/RelativeNeutralEquivalence.lean) with the induced braiding is linearly braided equivalent to `Z(D)`.

<a id="p24"></a>
### 24 · Deepak Naidu, Dmitri Nikshych and Sarah Witherspoon, [Fusion subcategories of representation categories of twisted quantum doubles of finite groups](https://arxiv.org/abs/0810.0032v2) (2009)

[Lean reader](../../papers/P2009_Naidu_Nikshych_Witherspoon_TwistedQuantumDoubles/Main.lean)

**Theorems 1.2 and 5.11, Lemma 5.10, Propositions 6.1 and 6.5(i).** For a finite group and normalized cocycle, [`subcategoryClassification`](../../CatLib/Models/GradedVec/Twist/DoubleSubcategoryClassification.lean) is a bijection from triples `(K,H,B)` to fusion subcategories of right representations of the twisted double. The normal subgroups commute elementwise. The invariant twisted bicharacter `B(a,b)` specifies the action of `b ∈ H` on flux `a ∈ K`.

The new [centralizer, inclusion and symmetry formulas](../../CatLib/Models/GradedVec/Twist/DoubleSubcategoryOrder.lean) use [transport through braided equivalence](../../CatLib/FusionCategory/CentralizerTransport.lean). Centralization takes `(K,H,B)` to `(H,K,(Bᵀ)⁻¹)`. Inclusion requires `K ≤ K′`, `H′ ≤ H` and agreement on `K × H′`. These criteria turn categorical tests into finite subgroup calculations.

<a id="p25"></a>
### 25 · Alexei Davydov and Darren Simmons, [On Lagrangian algebras in group-theoretical braided fusion categories](https://arxiv.org/abs/1603.04650v1) (2016)

[Lean reader](../../papers/P2016_Davydov_Simmons_LagrangianAlgebras/Main.lean)

**Theorem 2.19, Corollary 2.21 and Theorem 3.2 over ℂ.** In the center of finite graded spaces with normalized associator, [`connectedEtale_iff_datum`](../../CatLib/Models/GradedVec/Twist/EtaleClassification.lean) describes connected étale algebras by a subgroup `H`, a normal subgroup `F ◁ H` and compatible cochains. Full support `F = H` characterizes the Lagrangian case. [`fullSupportIsoFullCenter`](../../CatLib/Models/GradedVec/Twist/EtaleFullCenter.lean) identifies that algebra with the full center of the twisted subgroup algebra.

This also predicts the condensed theory. For a unitary associator [`connectedEtale_condensation`](../../CatLib/Models/GradedVec/Twist/EtaleLocalCenter.lean) constructs a braided equivalence to a pointed center on `H/F` for some cocycle. Identifying the explicit quotient cocycle and proving the ribbon equivalence of Theorem 2.20 remain separate.

<a id="p26"></a>
### 26 · Liang Kong, [Anyon condensation and tensor categories](https://arxiv.org/abs/1307.8244v7) (2021)

[Lean reader](../../papers/P20211109_Kong_AnyonCondensation/Main.lean)

**Theorem 2.15 and the categorical construction in the [addendum, Theorem ph 2.1](https://arxiv.org/pdf/1307.8244v7#page=41).** Given a twist-free connected étale algebra in a modular category, the local category `C_A⁰` models the condensed bulk and `C_A` models the wall. The maps to the wall are [free induction `X ↦ X ⊗ A`](../../CatLib/TensorCategory/Condensation/CentralInduction.lean) and [the inclusion of local modules](../../CatLib/TensorCategory/Condensation/LocalCenter.lean).

For a chosen Deligne product and the negative tensor convention on the wall, [`negativeCenterFactorization`](../../CatLib/FusionCategory/Center/NegativeCondensation.lean) identifies `Z(C_A,⊗₋) ≃ᵇʳ C ⊠ (C_A⁰)ʳᵉᵛ` by the two central lifts. This formulation specifies which braiding to reverse. The proof starts from the supplied algebra. It does not derive the physical hypotheses of the corrected statement or construct unitary structures.
