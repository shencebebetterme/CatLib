# 81–90 · Bicategories and fusion 2-categories

[Paper list](README.md) · [Paper catalog](../../papers/README.md) · [Client tests](../../Tests/InfluentialHigher.lean) · [Dependency audit and roadmap](../../CatLib/TwoCategory/README.md)

Start with [87](#p87) for the structure theorem on loops or [88](#p88) for reconstruction. The two use different parts of a 2-category. Composition of endomorphisms makes a monoidal category at **every** object. At the **tensor unit**, interchange with a second product supplies a braiding. A generator need not be the unit, or even simple.

```mermaid
flowchart TD
  A["81 · One-object bicategories"] --> B["82 · Adjunctions and mates"]
  A --> Y["83 · Representables and strictification"]
  Y --> V["84 · Functor categories as matrices"]
  B --> S["85 · Separable monads"]
  S --> C["86 · Condensations"]
  B --> F["87 · Simple objects and loops"]
  C --> M["88 · Generators and modules"]
  F --> M
  V --> M
  E["89 · Interchange on loops"] --> F
  E --> D["90 · Braided delooping and recovery"]
  A --> D
```

The arrows indicate useful mathematical connections. The [library index](../../CatLib/TwoCategory.lean) gives the actual imports. The dates for preprints refer to the first arXiv submission.

<a id="p81"></a>
### 81 · Jean Bénabou, [Introduction to bicategories](https://doi.org/10.1007/BFb0074299) (1967)

[Lean reader](../../papers/P1967_Benabou_IntroductionToBicategories/Main.lean)

**Construction.** Regard a monoidal category as the endomorphisms of a single object. Mathlib's `MonoidalSingleObj.endMonoidalStarFunctorEquivalence` returns the original category. The comparison functor is monoidal.

[Single](../../CatLib/TwoCategory/Single.lean) identifies adjunction data with duality data, proves that two-sided adjoints are equivalent to rigidity, and transfers local finite semisimplicity from a multifusion category. Taking a single object does not itself add sums or split condensations.

<a id="p82"></a>
### 82 · G. M. Kelly and Ross Street, [Review of the elements of 2-categories](https://doi.org/10.1007/BFb0063101) (1974)

[Lean reader](../../papers/P1974_Kelly_Street_ElementsOf2Categories/Main.lean)

**Mates and pasting, §2.** Mathlib's `Bicategory.mateEquiv_hcomp` and `mateEquiv_vcomp` compare the two orders of taking mates and pasting squares. [Adjoints](../../CatLib/TwoCategory/Adjoints.lean) proves the transitivity of the canonical comparisons between choices of right adjoint.

[Rewriting](../../CatLib/TwoCategory/Rewriting.lean) gives interchange for the horizontal composite and upgrades the mates correspondence to a linear equivalence under bilinearity of whiskering. The [client](../../Tests/TwoOmega.lean) moves a linear combination across two adjunctions.

<a id="p83"></a>
### 83 · Tom Leinster, [Basic Bicategories](https://arxiv.org/abs/math/9810017) (1998)

[Lean reader](../../papers/P1998_Leinster_BasicBicategories/Main.lean)

**Yoneda and coherence, §§2.1–2.3.** For a Cat-valued pseudofunctor on the opposite bicategory, evaluation at the identity gives an equivalence from strong transformations out of the representable to the fiber at the representing object. [Yoneda](../../CatLib/TwoCategory/Yoneda.lean) constructs the inverse and handles modifications. [Biuniversal elements](../../CatLib/TwoCategory/Universal.lean) give mediating 1-cells, unique lifts of 2-cells, and equivalent representing vertices.

[Strictification](../../CatLib/TwoCategory/Strictification.lean) takes the image of the representables in a strict pseudofunctor bicategory. The resulting comparison is locally an equivalence and essentially surjective up to object equivalence. This strictifies the bicategory. It does not transport an extra monoidal structure.

<a id="p84"></a>
### 84 · Josep Elgueta, [A strict totally coordinatized version of Kapranov and Voevodsky’s 2-category 2Vect](https://arxiv.org/abs/math/0406475) (2004)

[Lean reader](../../papers/P2004_Elgueta_Coordinatized2Vect/Main.lean)

**Theorem 3.11 in basis-free form.** A transformation between linear functors out of a split finite semisimple category is determined by its components on simple representatives. [Components](../../CatLib/TwoCategory/TwoVect/Components.lean) also reconstructs the transformation from these components. For split source and target, [Matrix](../../CatLib/TwoCategory/TwoVect/Matrix.lean) identifies the entire functor category with families of vector spaces indexed by pairs of simples. The entry at `(i,j)` is `Hom(Tⱼ,F(Sᵢ))`.

Over an algebraically closed field in the chosen universes, the hom category between ranks *m* and *n* has rank *mn*. [Sums](../../CatLib/TwoCategory/TwoVect/Sums.lean) proves that an object is a sum of exactly its rank in copies of Vect. [Deligne](../../CatLib/TwoCategory/TwoVect/Deligne.lean) gives the bilinear universal property. The paper's explicit gauge formulas for horizontal composition are outside this development.

<a id="p85"></a>
### 85 · Xiao-Wu Chen, [A note on separable functors and monads](https://arxiv.org/abs/1403.1332) (2014)

[Lean reader](../../papers/P2014_Chen_SeparableFunctorsAndMonads/Main.lean)

**Lemma 2.2, Lemmas 3.1–3.2 and 3.4, Proposition 3.5 and Corollary 3.6.** A [separable right adjoint](../../CatLib/CategoryTheory/SeparableFunctor.lean) is precisely one whose counit admits a natural section. Equivalently, the induced monad is separable and the [comparison functor](../../CatLib/CategoryTheory/SeparableComparison.lean) becomes an equivalence after [idempotent completion](../../CatLib/CategoryTheory/KaroubiComparison.lean). If the source of the right adjoint is idempotent complete, the comparison itself is an equivalence. [Algebras in Cat](../../CatLib/TwoCategory/Condensation/Cat.lean) also realizes the splitting in `Cat.{v,max u v}`.

**Lemma 4.3 and Lemma 4.4(1)–(2).** For a coherent group action, [coproducts of translates](../../CatLib/TensorCategory/Equivariantization/OrbitCoproduct.lean) give the left adjoint to forgetting equivariance. The [comparison](../../CatLib/TensorCategory/Equivariantization/StrictComparison.lean) is bijective on objects and fully faithful, even for infinite groups when those coproducts exist. For finite groups acting on an additive category, [averaging](../../CatLib/TensorCategory/Equivariantization/Separable.lean) proves separability of the forgetful functor and its monad when multiplication by the group order is bijective on every Hom group.

**Lemma 4.4(3).** Suppose the category is also pretriangulated and idempotent complete, and the action is by triangle functors with shift-compatible multiplication comparisons. For the [pointwise shift](../../CatLib/TensorCategory/Equivariantization/Shift.lean), there is a [unique pretriangulation](../../CatLib/TensorCategory/Equivariantization/Pretriangulated.lean) making the forgetful functor triangulated. A triangle is distinguished precisely when its image is. For existence, each arrow is a retract of an [induced arrow with a cone](../../CatLib/TensorCategory/Equivariantization/OrbitTriangle.lean). Complete the projector on the first two vertices to a triangle map. Its idempotence defect squares to zero, so [correcting by `3p² - 2p³`](../../CatLib/CategoryTheory/TriangleProjector.lean) and splitting yields the required cone. [Retracts of distinguished triangles](../../CatLib/CategoryTheory/TriangleRetract.lean) are distinguished. The [client](../../Tests/EquivariantTriangles.lean) needs no octahedral axiom.

**Proposition 4.1.** For an exact separable monad `M` on an abelian category `A`, the [bounded comparison](../../CatLib/CategoryTheory/BoundedMonad.lean) gives a triangle equivalence `Dᵇ(M-Mod A) ≌ M-Mod Dᵇ(A)`. The [derived adjunction](../../CatLib/CategoryTheory/BoundedDerived.lean) preserves the bounds. Idempotents split in the [heart](../../CatLib/CategoryTheory/HeartSplitting.lean) and hence on [all bounded objects](../../CatLib/CategoryTheory/BoundedSplitting.lean) by splitting projectors on successive [truncation triangles](../../CatLib/CategoryTheory/TriangleIdempotent.lean). This argument works for any t-structure on a pretriangulated category.

**Proposition 4.5.** For a coherent finite group action on `A` with group order invertible on Hom groups, [derive the action](../../CatLib/TensorCategory/Equivariantization/BoundedAction.lean) and the equivariance on the forgetful functor. The resulting [comparison](../../CatLib/TensorCategory/Equivariantization/BoundedEquivalence.lean) gives a triangle equivalence `Dᵇ(Aᴳ) ≌ Dᵇ(A)ᴳ` with the [pointwise shift](../../CatLib/TensorCategory/Equivariantization/BoundedShift.lean). Translates of the derived unit [exhibit the orbit coproduct](../../CatLib/CategoryTheory/DerivedOrbitCofan.lean). Thus comparison takes free objects to free objects, and [separability on both sides](../../CatLib/CategoryTheory/SeparableFactor.lean) extends the equivalence to their retracts. The [bounded client](../../Tests/BoundedComparison.lean) checks the standard localizations, triangle detection and the octahedral axiom.

**Remark 4.2, unbounded derived categories.** For an exact separable monad `M` on an abelian category `A`, the [derived comparison](../../CatLib/CategoryTheory/DerivedMonad.lean) from `D(M-Mod A)` to algebras for the derived monad on `D(A)` is a triangle equivalence if `D(M-Mod A)` is idempotent complete. The [degreewise adjunction](../../CatLib/CategoryTheory/DerivedSeparation.lean) descends through localization at quasi-isomorphisms. The derived forgetful functor is separable, so the comparison is fully faithful and induces an equivalence of Karoubi envelopes even without completeness. With completeness, [transport along the equivalence](../../CatLib/CategoryTheory/TriangleTransport.lean) supplies a shift and distinguished triangles detected by forgetting the action.

For a coherent action of a finite group whose order is invertible on Hom groups, the [same comparison](../../CatLib/TensorCategory/Equivariantization/Derived.lean) applies to the derived orbit monad. The [client](../../Tests/DerivedComparison.lean) checks both triangle functors and the octahedral axiom.

<a id="p86"></a>
### 86 · Davide Gaiotto and Theo Johnson-Freyd, [Condensations in higher categories](https://arxiv.org/abs/1905.09566) (2019)

[Lean reader](../../papers/P2019_Gaiotto_JohnsonFreyd_Condensations/Main.lean)

**Dimension two.** A condensation consists of arrows in opposite directions and a retraction of their composite onto the identity at the target. [Basic](../../CatLib/TwoCategory/Condensation/Basic.lean) works with nonunital special Frobenius data and derives coassociativity. [Induced](../../CatLib/TwoCategory/Condensation/Induced.lean) constructs the induced monad and its splitting. Condensations compose.

[Splitting](../../CatLib/TwoCategory/Condensation/Splitting.lean) recovers a separable splitting for a unital monad when its underlying condensation monad splits. This proves the criterion in a condensation-complete bicategory. Constructing the universal higher Karoubi envelope remains open here.

<a id="p87"></a>
### 87 · Christopher L. Douglas and David J. Reutter, [Fusion 2-categories and a state-sum invariant for 4-manifolds](https://arxiv.org/abs/1812.11933) (2018)

[Lean reader](../../papers/P2018_Douglas_Reutter_Fusion2CategoriesAndStateSums/Main.lean)

**Remark 1.2.10 and Proposition 1.2.19.** With adjoints and local finite semisimplicity, [Semisimple](../../CatLib/TwoCategory/Semisimple.lean) proves that endomorphisms form a multifusion category. Over a splitting field, an object has simple identity precisely when its endomorphism category is fusion. [Components](../../CatLib/TwoCategory/Components.lean) proves that a composite of nonzero arrows through a simple object is nonzero. This makes linkage by a nonzero arrow transitive on simples.

**Theorem 1.4.9.** [Reconstruction](../../CatLib/TwoCategory/Reconstruction.lean) proves that a finite semisimple 2-category is biequivalent to the bicategory of finite semisimple modules over a multifusion category. It uses the decomposed definition in [Generator](../../CatLib/TwoCategory/Generator.lean), an algebraically closed base field of characteristic zero, and a 1-cell universe large enough to contain the 2-cells. The equivalence works for any generator in the sense of sums and condensations. The argument is detailed in [88](#p88).

**Loops.** In the strict-unit Gray monoid convention, [Fusion](../../CatLib/TwoCategory/Fusion.lean) proves that the loops at a simple tensor unit form a braided fusion category over an algebraically closed field. The theorem identifies the braiding with the actual interchange crossing from [89](#p89). The unit generates in the connected case. In characteristic zero and matching universes, [the comparison at the unit](../../CatLib/TwoCategory/Connected.lean) is a biequivalence of the underlying bicategories. A monoidal structure on this comparison remains to be constructed.

[Strong](../../CatLib/TwoCategory/Strong.lean) treats the bosonic convention of [Johnson-Freyd and Yu](https://arxiv.org/abs/2010.07950). It proves the rank-one criterion, symmetry of the crossing, and over an algebraically closed field a linear braided equivalence with Vect. See [pointed classification](Structural.md#p108) for the scalar models.

**Sections 2.2–3.4 and Appendix B.** Continue with [traces and dimensions](StateSum.md#p109), [the normalized 10j sum](StateSum.md#p111) and [pointed bistellar invariance](StateSum.md#p112). [Theorem 3.3.13](../../CatLib/TwoCategory/StateSum/Invariant.lean) proves oriented PL invariance for spherical prefusion data on singular combinatorial four-manifolds.

<a id="p88"></a>
### 88 · Thibault D. Décoppet, [Multifusion Categories and Finite Semisimple 2-Categories](https://arxiv.org/abs/2012.15774) (2020)

[Lean reader](../../papers/P20201231_Decoppet_MultifusionCategories/Main.lean)

**Steps toward Theorem 2.1.7 and Lemma 2.1.11.** Given finite sums, simple decompositions and finitely many simple classes, a sum of representatives generates under sums and condensations. [Generator](../../CatLib/TwoCategory/Generator.lean) proves this by summing the individual retractions. In a connected finite semisimple 2-category any simple object generates. In [2Vect](../../CatLib/TwoCategory/TwoVect/Sums.lean) this is true of every positive-rank object.

[ModCat](../../CatLib/TwoCategory/Modules.lean) uses left module categories, so right multiplication realizes the endomorphisms of the regular module with Lean's diagrammatic composition. The equivalence is linear and monoidal. Over an algebraically closed field of characteristic zero the development gives local finite semisimplicity and presentations by separable algebras. In matching universes, [the regular inclusion](../../CatLib/TwoCategory/Modules/Embedding.lean) is locally an equivalence and every object is a condensation of its image. Precomposition recovers the module action naturally.

The paper's generator definition includes a universal property. The Lean predicate `Generates` records the explicit operations sufficient to reach every object. For this sense of generation, the [comparison pseudofunctor](../../CatLib/TwoCategory/Comparison.lean) sends `X` to the module `Hom(G,X)`. [Local equivalence](../../CatLib/TwoCategory/LocalEquivalence.lean) follows from descent of 2-cells and a finite resolution of each identity. [Splitting a separable algebra](../../CatLib/TwoCategory/SplitHom.lean) supplies an object realizing its category of modules. These arguments prove the [underlying biequivalence](../../CatLib/TwoCategory/Reconstruction.lean) without using the universal extension property of Cauchy completion. The latter and the equivalence of entire 3-categories are open here.

<a id="p89"></a>
### 89 · André Joyal and Joachim Kock, [Weak units and homotopy 3-types](https://arxiv.org/abs/math/0602084) (2006)

[Lean reader](../../papers/P2006_Joyal_Kock_WeakUnits/Main.lean)

**Proposition 1.3, unit comparison case.** The [Eckmann–Hilton construction](../../CatLib/TwoCategory/Gray/EckmannHilton.lean) takes a binary pseudofunctor with monoidal identifications of its two unit restrictions on loops. It derives naturality and both hexagons from interchange, producing a `BraidedCategory` on the existing monoidal category of endomorphisms.

[Gray monoids](../../CatLib/TwoCategory/Gray/Monoid.lean) supply the identifications by strict unit laws. The cubical convention follows [Bourke and Gurski, Definition 3.6](https://arxiv.org/abs/1508.07789). The full construction from an arbitrary cancellable weak unit and the realization of homotopy 3-types are outside this scope.

<a id="p90"></a>
### 90 · Eugenia Cheng and Nick Gurski, [The periodic table of n-categories for low dimensions II. Degenerate tricategories](https://arxiv.org/abs/0706.2307) (2007)

[Lean reader](../../papers/P2007_Cheng_Gurski_DegenerateTricategories/Main.lean)

**Proposition 2.7 and the multiplication in Theorem 2.8.** The [interchange proof](../../CatLib/TwoCategory/Gray/Interchange.lean) uses two compatible multiplications to obtain a braiding. In the converse direction [Delooping](../../CatLib/TwoCategory/Gray/Delooping.lean) constructs the one-object tensor pseudofunctor from a braided category. [Coherent](../../CatLib/TwoCategory/Gray/Coherent.lean) uses identity object components for the associator and unitors and proves the pentagon and triangle. This is the one-object step of [Douglas–Reutter, Construction 2.1.19](#p87).

The round trip recovers the original braiding with the same orientation. `Gray.Braided.comparisonBraided` certifies the comparison functor. The [seven benchmarks](../../Tests/TwoModels.lean) use this before any completion. There is no claimed equivalence of full tricategories.
