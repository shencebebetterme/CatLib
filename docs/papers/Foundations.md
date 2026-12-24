# 39–50 · Coherence, reconstruction and semisimplification

[Paper catalog](../../papers/README.md) · [Standalone applications and axiom checks](../../Tests/InfluentialFoundations.lean)

These results explain when it is safe to change the presentation of a category. A strict model simplifies associativity, a generator replaces a functor by its value on one object, and a trace quotient removes negligible morphisms. The last operation can change the simple objects, so the proof identifies exactly which indecomposables survive.

## Dependencies

```mermaid
flowchart TD
  M["39 · Monoidal words"] --> B["41 · Braided strictification"]
  U["40 · Cancellable units"] --> T["Unit comparison for tensorators"]
  G["Skeletal associators and third cohomology"] --> C["42 · 2-groups"]
  G --> Q["41 · Quadratic forms"]
  A["Balanced families and adjunctions"] --> W["43 · Watts"]
  E["Exterior powers and symmetric dimensions"] --> D["44 · Tannakian criterion"]
  P["Projective covers"] --> F["45 · Regular object"]
  P --> R["46 · Distinguished object and fourth dual"]
  H["Split Hopf projections"] --> Y["47 · Braided coinvariants"]
  I["Cyclicity and partial traces"] --> N["Two-sided tensor ideal"]
  N --> S["48 · Spherical quotient"]
  I --> K["Finite length and the trace radical"]
  K --> L["Schur generators and graded spaces"]
  L --> SS["49 · Semisimplification"]
  S --> SS
  V["Positive simple dimensions"] --> Z["50 · Uniqueness of the ribbon"]
```

## Coherence and classification

<a id="p39"></a>
### 39 · Saunders Mac Lane, [Natural associativity and commutativity](https://www.mscs.dal.ca/~selinger/papers/papers/graphical-bib/public/MacLane-natural-associativity-and-commutativity-1963.pdf#page=6) (1963)

[Lean reader](../../papers/P1963_MacLane_NaturalAssociativity/Main.lean)

**Theorem 3.1, associativity.** Composites of associators and unitors between the same formal source and target words agree. Equality of the evaluated objects alone does not suffice. The modern unital form is Mathlib’s [thinness of the free monoidal category](https://leanprover-community.github.io/mathlib4_docs/Mathlib/CategoryTheory/Monoidal/Free/Coherence.html#CategoryTheory.FreeMonoidalCategory.subsingleton_hom). For an actual category, [evaluation of words](../../CatLib/CategoryTheory/Monoidal/MonoidalStrictification.lean) gives a monoidal equivalence from a strict model. This entry covers associativity and units. It leaves the paper’s symmetric coherence results separate.

<a id="p40"></a>
### 40 · Joachim Kock, [Elementary remarks on units in monoidal categories](https://arxiv.org/abs/math/0507349) (2006 revision)

[Lean reader](../../papers/P2006_Kock_UnitsInMonoidalCategories/Main.lean)

**Proposition 2.19, uniqueness.** Suppose tensoring on the left by each of `I,J` is fully faithful, with isomorphisms `m : I ⊗ I ≅ I` and `n : J ⊗ J ≅ J`. There is a [unique multiplicative isomorphism](../../CatLib/CategoryTheory/Monoidal/UnitUniqueness.lean) `e : I ≅ J`. In particular, the [unit comparison for a tensorator](../../CatLib/CategoryTheory/Monoidal/UnitComparison.lean) is forced by cancellation at the image of the unit. The ambient categories already have units. The comparison between different definitions of a unit on an arbitrary category with multiplication is outside this proof.

<a id="p41"></a>
### 41 · André Joyal and Ross Street, [Braided tensor categories](https://doi.org/10.1016/aima.1993.1055) (1993)

[Lean reader](../../papers/P1993_Joyal_Street_BraidedTensorCategories/Main.lean)

**§2 and Theorem 3.3, selected cases.** The unit identity `(β_ X (𝟙_ C)).hom ≫ (λ_ X).hom = (ρ_ X).hom` and [braided strictification](../../CatLib/CategoryTheory/Monoidal/BraidedStrictification.lean) let both directions of the word equivalence preserve crossings. For skeletal braided categorical groups with finite source group and fixed coefficients, [a label map lifts](../../CatLib/CategoryTheory/Monoidal/SkeletalBraidedFunctor.lean) exactly when it preserves `x ↦ c(x,x)`. The [pointed fusion classification](../../CatLib/FusionCategory/Pointed/PreMetricClassification.lean) gives an equivalence with finite pre-metric groups over an algebraically closed field. General braided categorical groups and the full characterization of coherence by braids are beyond these cases.

<a id="p42"></a>
### 42 · John C. Baez and Aaron D. Lauda, [Higher-Dimensional Algebra V. 2-Groups](https://arxiv.org/abs/math/0307200) (2004)

[Lean reader](../../papers/P2004_Baez_Lauda_TwoGroups/Main.lean)

**Corollary 44.** The [classification equivalence](../../CatLib/CategoryTheory/Monoidal/CategoricalGroupClassification.lean) sends a categorical group to the group of object classes, the module of automorphisms of the unit and the associator class in third cohomology. Its inverse builds a category from a cocycle representative. `CategoricalGroup.equivalent_iff` compares two inputs up to monoidal equivalence. This is the classification of objects up to equivalence, without a claim about the entire 2-category of functors and transformations.

## Functors and reconstruction

<a id="p43"></a>
### 43 · Charles E. Watts, [Intrinsic characterizations of some additive functors](https://doi.org/10.1090/S0002-9939-1960-0118757-0) (1960)

[Lean reader](../../papers/P1960_Watts_AdditiveFunctors/Main.lean)

**Theorem 1, tensor-product characterization.** For any ring `R`, let `F` be an additive, right-exact functor from all left `R`-modules to an abelian category, preserving arbitrary direct sums of the given universe. [Evaluation on the regular module](../../CatLib/CategoryTheory/Abelian/ModuleEilenbergWatts.lean) equips `F(R)` with the right action from right multiplications. For every `X`, the family `x ↦ F.map (r ↦ r • x)` exhibits `F(X)` as the tensor product by the [universal property for balanced maps](../../CatLib/CategoryTheory/Abelian/TensorPresentation.lean). The proof transports a family across an adjunction and evaluates at `1`. For finite-dimensional algebras the [finite-module equivalence](../../CatLib/CategoryTheory/Abelian/FiniteWattsMonoidal.lean) also identifies composition with bimodule tensor product. The other representability theorems of the paper are separate.

<a id="p44"></a>
### 44 · Pierre Deligne, [Catégories tannakiennes](https://www.math.columbia.edu/~dejong/tannakian/Deligne-Categories-tannakiennes.pdf#page=55) (1990)

[Lean reader](../../papers/P1990_Deligne_CategoriesTannakiennes/Main.lean)

**Theorem 7.1, symmetric fusion case.** Over ℂ, three conditions are equivalent. There is a symmetric fiber functor, all categorical dimensions are nonnegative integers, and each object has a vanishing positive exterior power. It suffices to check dimensions on the simples. [Natural dimensions and exterior powers](../../CatLib/FusionCategory/Symmetric/NaturalDimension.lean) are equivalent over any algebraically closed field of characteristic zero. The implication to a fiber functor uses the complex [positive symmetric criterion](../../CatLib/FusionCategory/Symmetric/Deligne.lean). The more general nonsemisimple setting of the paper is open here.

<a id="p45"></a>
### 45 · Pavel Etingof and Victor Ostrik, [Finite tensor categories](https://arxiv.org/abs/math/0301027v2) (2003)

[Lean reader](../../papers/P2003_Etingof_Ostrik_FiniteTensorCategories/Main.lean)

**Theorem 2.5 and Corollary 2.8.** A dominant additive quasi-tensor functor `F : C ⥤ D` between finite tensor categories over an algebraically closed field [preserves projectives](../../CatLib/TensorCategory/RegularImage.lean). Here [quasi-tensor](../../CatLib/TensorCategory/TensorStructure.lean) includes faithful, exact and linear, with natural tensor and unit isomorphisms. When the source is integral, the [image of the regular object](../../CatLib/TensorCategory/RegularImageConsequences.lean) is isomorphic to a sum of `FPdim(C) / FPdim(D)` copies of the target regular object. The proof of positivity and integrality of this multiplicity comes with the object isomorphism. For nonintegral categories the reader includes the projective multiplicity formula.

<a id="p46"></a>
### 46 · Pavel Etingof, Dmitri Nikshych and Victor Ostrik, [An analogue of Radford’s S⁴-formula for finite tensor categories](https://arxiv.org/abs/math/0404504v1) (2004)

[Lean reader](../../papers/P2004_Etingof_Nikshych_Ostrik_RadfordFormula/Main.lean)

**Theorem 3.3.** For a finite tensor category over an algebraically closed field, [Radford’s natural isomorphism](../../CatLib/TensorCategory/Distinguished/Radford.lean) identifies the double right dual with the double left dual conjugated by the distinguished invertible object. With CatLib’s convention for `D` the outer factors are `Dᘁ` on the left and `D` on the right. [Monoidal compatibility](../../CatLib/TensorCategory/Distinguished/RadfordUnitComparison.lean) includes the unit and a positive power for which the two double duals are monoidally isomorphic.

<a id="p47"></a>
### 47 · David E. Radford, [The structure of Hopf algebras with a projection](https://doi.org/10.1016/0021-8693(85)90124-3) (1985)

[Lean reader](../../papers/P1985_Radford_HopfAlgebrasWithProjection/Main.lean)

**Theorem 3(d), biproduct.** Given split maps `K → A → K` of Hopf algebras over a field, the [coinvariants](../../CatLib/HopfAlgebra/Radford/BraidedHopf.lean) form a braided Hopf algebra in left-left Yetter–Drinfeld coordinates. [Bosonization](../../CatLib/HopfAlgebra/Radford/Bosonization.lean) reconstructs `A` by `b ⊗ h ↦ b * i(h)`. Separate multiplication, comultiplication and antipode identities describe this normal form. The bialgebra comparison needs only a bialgebra structure on `A`. Neither algebra has a finite-dimensionality hypothesis.

## Quotients and positivity

<a id="p48"></a>
### 48 · John W. Barrett and Bruce W. Westbury, [Spherical categories](https://arxiv.org/abs/hep-th/9310164v2) (1998 revision)

[Lean reader](../../papers/P1998_Barrett_Westbury_SphericalCategories/Main.lean)

**Theorem 2.9, linear categories over a field.** Start with a rigid linear monoidal category with a spherical pivot. Declare `f ∼ g` when all closures `tr (f ≫ a)` and `tr (g ≫ a)` agree. [Partial trace identities](../../CatLib/TensorCategory/Pivotal/TraceIdeal.lean) make this a congruence stable under tensoring on both sides. The general [monoidal quotient](../../CatLib/CategoryTheory/Monoidal/Quotient.lean) has strong monoidal projection. It carries the projected duals, pivot and [nondegenerate spherical trace](../../CatLib/TensorCategory/Pivotal/SphericalQuotient.lean). In particular, testing against every reverse morphism detects zero in the actual quotient. No assumption of semisimplicity or simplicity of the tensor unit is needed. The [linear quotient](../../CatLib/CategoryTheory/Abelian/TraceQuotient.lean) also inherits finite biproducts when they exist.

<a id="p49"></a>
### 49 · Pavel Etingof and Victor Ostrik, [On semisimplification of tensor categories](https://arxiv.org/abs/1801.04409v4) (2019 revision)

[Lean reader](../../papers/P2019_Etingof_Ostrik_Semisimplification/Main.lean)

**Lemmas 2.2–2.3 and Proposition 2.4.** In a locally finite abelian category over an algebraically closed field, the [trace radical test](../../CatLib/CategoryTheory/Abelian/TraceRadical.lean) reduces to entries between indecomposables. An entry survives exactly when it is an isomorphism onto an object of nonzero dimension. The [linear quotient](../../CatLib/CategoryTheory/Semisimple/TraceQuotient.lean) has these surviving isomorphism classes as its simple classes. The equivalence with graded vector spaces is linear. The tensor product comes from projection as in 48.

For a spherical tensor category over an algebraically closed field, [semisimplification](../../CatLib/TensorCategory/Pivotal/Semisimplification.lean) has a tensor category structure and finite semisimple decompositions. It is fusion precisely when there are finitely many surviving classes. The Lean construction uses objects in `Type (u+1)`, Hom spaces over a field in `Type u` and a `u`-small set of surviving labels. Local finiteness supplies finite length and finite-dimensional Hom spaces. This covers the abelian case, leaving the Karoubian generalization in Theorem 2.6 and its applications separate.

<a id="p50"></a>
### 50 · César Galindo, [On braided and ribbon unitary fusion categories](https://arxiv.org/abs/1209.2022v3) (2024 revision)

[Lean reader](../../papers/P20241206_Galindo_UnitaryFusionCategories/Main.lean)

**Theorems 3.2 and 3.5 and Proposition 3.4.** Every braiding on a unitary fusion category is [automatically unitary](../../CatLib/FusionCategory/Unitarity/Braiding/Inverse.lean). For that braiding and the given dagger there is [exactly one unitary ribbon](../../CatLib/FusionCategory/Unitarity/PseudoUnitary.lean). Neither pseudo-unitarity nor weak integrality is assumed.

Given one ribbon structure, the [torsor of ribbon structures](../../CatLib/TensorCategory/Ribbon/RibbonStructures.lean) is parametrized by the involutive tensor automorphisms of the identity. A complex braided fusion category is pseudo-unitary exactly when it has a [unique positive ribbon](../../CatLib/FusionCategory/Dimension/PositiveRibbon.lean). Thus two unitary ribbon structures for a fixed dagger coincide, including the natural transformations on nonsimple objects.

In a complex braided fusion category with a compatible C*-structure, [every ribbon twist is unitary](../../CatLib/TensorCategory/Unitary/Twist.lean). Vafa gives finite-order scalars on simple objects, and dagger naturality extends the result to every object. With a unitary tensor structure the two [standard closures](../../CatLib/TensorCategory/Unitary/PositiveStandard.lean) on a simple have positive common value, whose square is the intrinsic squared norm. This identifies both closures with the positive ribbon trace.

The [closure bound](../../CatLib/FusionCategory/Unitarity/ClosureBound.lean) proves pseudo-unitarity even without a braiding. Write `d(X)` for the positive standard dimension of a simple object. For an orthogonal decomposition of `X ⊗ Y`, positivity of the square of the difference of the dual maps gives `∑ d(Z) ≤ d(X)d(Y)`, counting summands with multiplicity. Choose a simple `Y` minimizing `d(Y)/FPdim(Y)`. Additivity and multiplicativity of FP dimension now give `FPdim(X) ≤ d(X)`. The reverse bound on squared norms gives equality, hence pseudo-unitarity. With any braiding, [positivity is equivalent to CatLib’s unitary ribbon condition](../../CatLib/FusionCategory/Dimension/UnitaryRibbon.lean).

## Checking this collection

```powershell
lake build papers
lake env lean -DautoImplicit=false Tests/InfluentialFoundations.lean
lake env lean -DautoImplicit=false Tests/TraceQuotient.lean
```
