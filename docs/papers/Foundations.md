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

**Theorems 3.1, 4.2 and 5.1.** The [three coherence criteria](../../CatLib/CategoryTheory/Monoidal/StringDiagram/IterateCoherence.lean) concern natural isomorphisms between bracketed functors of any finite arity. Iterates start with the projections. The [generated paths](../../CatLib/CategoryTheory/Monoidal/StringDiagram/MacLanePaths.lean) allow composition, inverses and application inside either input. Coherence compares paths with the same formal endpoints, with each variable used at most once. Different variables may take equal values.

For associativity alone, coherence is equivalent to the pentagon. With commutation, add involutivity and one hexagon. These results require no unit. The proof [adjoins a formal unit](../../CatLib/CategoryTheory/Monoidal/FormalUnit.lean) and [reflects equality](../../CatLib/CategoryTheory/Monoidal/StringDiagram/MacLaneTransport.lean) along the inclusion. With a fixed ground object and natural left identity, the criterion includes (5.2) and both diagrams of (5.3). The triangle implies the other two [unit equations](../../CatLib/CategoryTheory/Monoidal/Commutor.lean). There are also [pointwise versions](../../CatLib/CategoryTheory/Monoidal/StringDiagram/MacLaneCoherence.lean) and a [monoidal equivalence with a strict word model](../../CatLib/CategoryTheory/Monoidal/MonoidalStrictification.lean).

**Permutations and §6.** [Splitting off one letter at a time](../../CatLib/CategoryTheory/Monoidal/StringDiagram/SymmetricCoherence.lean) reduces symmetric coherence to words of length at most one. With repeated letters every label-preserving bijection of occurrences [has a path](../../CatLib/CategoryTheory/Monoidal/StringDiagram/RealizeRoute.lean), and [paths inducing the same permutation](../../CatLib/CategoryTheory/Monoidal/StringDiagram/PermutationCoherence.lean) have the same value. Evaluating on a single [tuple of distinct inputs](../../CatLib/CategoryTheory/Monoidal/StringDiagram/DetectRoute.lean) in the category of types detects the permutation. The [canonical action](../../CatLib/CategoryTheory/Monoidal/StringDiagram/RoutingIso.lean) respects composition, disjoint blocks and block interchange. For an individual object this gives a group homomorphism to the automorphisms of a tensor power. The subgroup wording of §6 needs faithfulness. On two copies of the tensor unit, the nonidentity transposition acts trivially.

<a id="p40"></a>
### 40 · Joachim Kock, [Elementary remarks on units in monoidal categories](https://arxiv.org/abs/math/0507349) (2006 revision)

[Lean reader](../../papers/P2006_Kock_UnitsInMonoidalCategories/Main.lean)

**Propositions 1.7, 2.9 and 2.19.** Begin with a category, a bifunctor, an invertible associator and the pentagon. No unit is chosen. The [unit correspondence](../../CatLib/CategoryTheory/Monoidal/SaavedraUnit.lean) identifies pairs of natural unit constraints satisfying the triangle with cancellable objects equipped with an isomorphism `I ⊗ I ≅ I`. It includes Kelly’s implication and its converse, Corollary 2.10. Each constraint determines the other. Associativity of the multiplication follows from the pentagon and cancellation.

For a map of units, [compatibility on the left is equivalent to compatibility on the right](../../CatLib/CategoryTheory/Monoidal/UnitMorphism.lean). The [isomorphism of categories](../../CatLib/CategoryTheory/Monoidal/UnitCategory.lean) fixes the underlying arrows. Every hom set has one element, so the categories are contractible when inhabited. Their [tensor product](../../CatLib/CategoryTheory/Monoidal/UnitTensor.lean) has the multiplication of §2.21, without a braiding. In a category with a chosen unit, [uniqueness of the multiplicative comparison](../../CatLib/CategoryTheory/Monoidal/UnitUniqueness.lean) also follows from cancellation on the left alone.

**Propositions 3.5, 3.6, 3.13 and 3.17.** For a strong multiplicative functor, the [single multiplication equation](../../CatLib/CategoryTheory/Monoidal/StrongUnit.lean) on its comparison isomorphism is equivalent to both unitor equations. The comparison exists exactly when the image is a unit with the induced multiplication. The [unique lift to categories of units](../../CatLib/CategoryTheory/Monoidal/UnitLift.lean) preserves the original tensorator. Lemma 3.15 handles multiplicative natural transformations. The [functor on categories of units](../../CatLib/CategoryTheory/Monoidal/UnitPresentation.lean) preserves identities and composition. Changing presentations gives [strict 2-functors](../../CatLib/CategoryTheory/Monoidal/UnitTwoFunctor.lean) inverse on objects, functors and transformations.

**Proposition 4.5 and §5.** The [category of Saavedra monoids](../../CatLib/CategoryTheory/Monoidal/SaavedraMonoid.lean) is isomorphic to Mathlib’s category of monoid objects. [Gentleness](../../CatLib/CategoryTheory/Monoidal/GentleFunctor.lean) of a functor from a contractible category is equivalent to cancellability of any one image, with the [one-point description](../../CatLib/CategoryTheory/Monoidal/PointUnit.lean) on objects and arrows. For Proposition 5.5 the [comparison with the canonical presentation](../../CatLib/CategoryTheory/Monoidal/FairUnit.lean) is a multiplicative equivalence over the base. A multiplicative square gives a comparison for any two chosen indices. This is an equivalence of indexing categories. Treating the displayed squares as literal morphisms of an ordinary category would require an isomorphism on the indexing categories for a presentation to be isomorphic to its canonical replacement.

**Proposition 6.2, Lemmas 6.3–6.4 and 6.5(b).** A [gentle semigroup map](../../CatLib/CategoryTheory/Monoidal/GentleAction.lean) gives the unit laws on the image of the unit. Epicity of the two families of tensorators at the unit extends these laws to all images. The resulting [bijection with Mathlib’s lax monoidal structures](../../CatLib/CategoryTheory/Monoidal/LaxUnit.lean) preserves the tensorator and the unit map. Epicity follows from gentleness if every source object is isomorphic to the unit.

**Limits and examples.** The [one-object and two-object examples](../../CatLib/CategoryTheory/Monoidal/UnitExamples.lean) address Remark 2.18 and the distinction in §5.5. In the one-object category of natural numbers under addition, the arrow `1` is monic and epic but tensoring with it misses `0`. A two-object codiscrete category presents the unit of the point category, whose category of units has just one object.

For Lemma 6.5(a) and Remark 6.7, a [four-object monoidal category](../../CatLib/CategoryTheory/Monoidal/OneSidedTensor.lean) admits a [lax multiplicative endofunctor](../../CatLib/CategoryTheory/Monoidal/OneSidedUnit.lean) with a gentle unit comparison. The comparison and every tensorator are monic. The left unit equation holds for every object, but one right tensorator fails to be epic and the right equation fails at that object. Tensoring the comparison on the left by this object destroys monicity. The valid monic-action criterion in `LaxTensorator.lr_of_mono` assumes monicity of the actual composites.

<a id="p41"></a>
### 41 · André Joyal and Ross Street, [Braided tensor categories](https://doi.org/10.1016/aima.1993.1055) (1993)

[Lean reader](../../papers/P1993_Joyal_Street_BraidedTensorCategories/Main.lean)

**Braided coherence.** Two structural paths with the same bracketed endpoints agree for every valuation in every braided monoidal category exactly when [their Artin braids agree](../../CatLib/CategoryTheory/Monoidal/StringDiagram/BraidCoherence.lean). This includes repeated labels, constants, inverse crossings and arbitrary brackets. There is an equivalent criterion for equality of natural isomorphisms. Mapping all letters to the single generating strand tests necessity. For sufficiency the proof embeds the target into [formal coproducts](../../CatLib/CategoryTheory/Monoidal/FormalInclusion.lean), reducing to the action on tensor powers without assuming that the target has coproducts. [Double crossings](../../CatLib/CategoryTheory/Monoidal/Braid/Permutation.lean) distinguish this criterion from the symmetric one.

**The braid category.** Its [automorphism groups](../../CatLib/CategoryTheory/Monoidal/Braid/Category.lean) are the Artin groups presented by the distant and adjacent relations. Juxtaposition and the [block braids](../../CatLib/CategoryTheory/Monoidal/Braid/Braided.lean) give a strict braided monoidal category. [Evaluation at one strand](../../CatLib/CategoryTheory/Monoidal/Braid/Universal.lean) is an equivalence between strong braided monoidal functors into a target and the target itself. The inverse uses the Artin action on tensor powers. Every arrow between the two values on the generator extends uniquely to a monoidal natural transformation.

**Coloured braids.** The [realization criterion](../../CatLib/CategoryTheory/Monoidal/Braid/Realization.lean) tests whether a given braid transports the source labels to the required output tuple. Every such braid has a structural expression, so the [category of labelled braids](../../CatLib/CategoryTheory/Monoidal/Braid/Coloured.lean) has the [free braided universal property on any set of objects](../../CatLib/CategoryTheory/Monoidal/Braid/Free.lean). Its inverse on families evaluates the structural paths, and on arrows uses the componentwise tensor product. All these results concern algebraic Artin braids.

**Strictification and Theorem 3.3, selected cases.** The unit identity `(β_ X (𝟙_ C)).hom ≫ (λ_ X).hom = (ρ_ X).hom` and [braided strictification](../../CatLib/CategoryTheory/Monoidal/BraidedStrictification.lean) let both directions of the word equivalence preserve crossings. For skeletal braided categorical groups with finite source group and fixed coefficients, [a label map lifts](../../CatLib/CategoryTheory/Monoidal/SkeletalBraidedFunctor.lean) exactly when it preserves `x ↦ c(x,x)`. The [pointed fusion classification](../../CatLib/FusionCategory/Pointed/PreMetricClassification.lean) gives an equivalence with finite pre-metric groups over an algebraically closed field. General braided categorical groups are outside this entry.

<a id="p42"></a>
### 42 · John C. Baez and Aaron D. Lauda, [Higher-Dimensional Algebra V. 2-Groups](https://arxiv.org/abs/math/0307200) (2004)

[Lean reader](../../papers/P2004_Baez_Lauda_TwoGroups/Main.lean)

**Corollary 44.** The [classification equivalence](../../CatLib/CategoryTheory/Monoidal/CategoricalGroupClassification.lean) sends a categorical group to the group of object classes, the module of automorphisms of the unit and the associator class in third cohomology. Its inverse builds a category from a cocycle representative. `CategoricalGroup.equivalent_iff` compares two inputs up to monoidal equivalence. This is the classification of objects up to equivalence, without a claim about the entire 2-category of functors and transformations.

## Functors and reconstruction

<a id="p43"></a>
### 43 · Charles E. Watts, [Intrinsic characterizations of some additive functors](https://doi.org/10.1090/S0002-9939-1960-0118757-0) (1960)

[Lean reader](../../papers/P1960_Watts_AdditiveFunctors/Main.lean)

**Theorem 1, tensor products.** Let `R` be any ring. A functor from all left `R`-modules to an abelian category has a [balanced tensor presentation](../../CatLib/CategoryTheory/Abelian/TensorPresentation.lean) exactly when it is right exact and preserves arbitrary direct sums in the given universe. Right exactness already implies additivity. The [forward construction](../../CatLib/CategoryTheory/Abelian/ModuleEilenbergWatts.lean) equips `F(R)` with the [right action](../../CatLib/CategoryTheory/Abelian/Watts/Regular.lean) of right multiplications. In the other direction the universal property gives the [tensor–Hom adjunction](../../CatLib/CategoryTheory/Abelian/Watts/Transpose.lean) and hence preservation of colimits. For modules over an arbitrary second ring the [natural isomorphism](../../CatLib/CategoryTheory/Abelian/Watts/Tensor.lean) identifies the map `F(r ↦ r • x)` with `v ↦ v ⊗ x`. The [universal property in elements](../../CatLib/CategoryTheory/Abelian/Watts/Universal.lean) also identifies the value of tensoring at `R` with the coefficient, compatibly with its action.

**Hom functors.** Let `R` and `S` be arbitrary rings. A functor from left `R`-modules or their opposite to left `S`-modules is representable by Hom with the appropriate scalar action exactly when it is left exact and preserves products. For the contravariant functor this means taking direct sums to products. The [adjoint criterion](../../CatLib/CategoryTheory/Abelian/Watts/Continuity.lean) gives the left adjoint `L`. In the [covariant case](../../CatLib/CategoryTheory/Abelian/Watts/HomFrom.lean) the right `S`-action on `L(S)` acts on maps by precomposition. In the [contravariant case](../../CatLib/CategoryTheory/Abelian/Watts/HomTo.lean) a left `S`-action acts by postcomposition. The [abelian group versions](../../CatLib/CategoryTheory/Abelian/Watts/Groups.lean) use evaluation at one on the integers. See also [Rotman, §5.3](https://www.matem.unam.mx/~javier/homologica/rotman.pdf#page=275) for the three module statements.

**The contravariant coefficient.** One can recover it directly from the given functor. On the [underlying group](../../CatLib/CategoryTheory/Abelian/Watts/Coefficient.lean) of `F(R)`, right multiplications induce a left `R`-action. It commutes with the [output action](../../CatLib/CategoryTheory/Abelian/Watts/Bimodule.lean) of `S`. The isomorphism takes `x ∈ F(X)` to the map sending `y ∈ X` to `F(r ↦ r • y)(x)`.

**Natural transformations.** The [contravariant](../../CatLib/CategoryTheory/Abelian/Watts/Yoneda.lean) and [covariant](../../CatLib/CategoryTheory/Abelian/Watts/Coyoneda.lean) Hom comparisons are equivalences of categories, reversing coefficient arrows in the covariant case. On the tensor side [evaluation at the regular module](../../CatLib/CategoryTheory/Abelian/Watts/Evaluation.lean) identifies natural transformations with intertwiners. For this last bijection only the source functor needs the direct-sum and right-exactness hypotheses. The target functor can be any additive functor. The [finite-dimensional version](../../CatLib/CategoryTheory/Abelian/FiniteWattsMonoidal.lean) also identifies composition with bimodule tensor product.

The [tensor](../../Tests/WattsTensor.lean), [Hom](../../Tests/WattsHom.lean) and [equivalence](../../Tests/WattsEquivalences.lean) clients apply the results over arbitrary rings and check the axioms of all reader declarations.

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

**Theorem 3.3.** The proof works over any field with CatLib’s usual simple unit and scalar endomorphisms of the unit. A projective cover with a split simple socle has a [split simple top](../../CatLib/TensorCategory/Distinguished/SplitSocle.lean). Applying this to the dual of the projective cover of the unit gives `End(D) = k` without a splitting hypothesis on the other simples. [Projective multiplicities](../../CatLib/TensorCategory/Distinguished/Basic.lean) then make the [coevaluation](../../CatLib/TensorCategory/Distinguished/Dimension.lean) an isomorphism.

[Radford’s natural isomorphism](../../CatLib/TensorCategory/Distinguished/Radford.lean) identifies the double right dual with the double left dual conjugated by the distinguished invertible object. With CatLib’s convention for `D` the outer factors are `Dᘁ` on the left and `D` on the right. [Monoidal compatibility](../../CatLib/TensorCategory/Distinguished/RadfordUnitComparison.lean) includes the unit and a positive power for which the two double duals are monoidally isomorphic. The [order of the double dual](../../CatLib/TensorCategory/Distinguished/RadfordPeriod.lean) divides twice any tensor order of `D`.

**Braided categories.** The [Drinfeld comparison](../../CatLib/TensorCategory/Distinguished/BraidedRadfordComparison.lean) identifies the composite obtained by braiding and cancelling the outer factors. The distinguished object [centralizes every object](../../CatLib/TensorCategory/Distinguished/BraidedRadford.lean). In a [factorizable category](../../CatLib/TensorCategory/Distinguished/FactorizableUnimodular.lean), testing with two projective covers in the Deligne tensor product identifies every transparent simple with the unit. In particular the category is unimodular. The [client](../../Tests/RadfordComparison.lean) checks all these conclusions over an arbitrary field.

<a id="p47"></a>
### 47 · David E. Radford, [The structure of Hopf algebras with a projection](https://doi.org/10.1016/0021-8693(85)90124-3) (1985)

[Lean reader](../../papers/P1985_Radford_HopfAlgebrasWithProjection/Main.lean)

**Theorem 3(d), biproduct.** Given split maps `K → A → K` of Hopf algebras over a field, the [coinvariants](../../CatLib/HopfAlgebra/Radford/BraidedHopf.lean) form a braided Hopf algebra in left-left Yetter–Drinfeld coordinates. [Bosonization](../../CatLib/HopfAlgebra/Radford/Bosonization.lean) reconstructs `A` by `b ⊗ h ↦ b * i(h)`. Separate multiplication, comultiplication and antipode identities describe this normal form. The bialgebra comparison needs only a bialgebra structure on `A`. Neither algebra has a finite-dimensionality hypothesis.

## Quotients and positivity

<a id="p48"></a>
### 48 · John W. Barrett and Bruce W. Westbury, [Spherical categories](https://arxiv.org/abs/hep-th/9310164v2) (1998 revision)

[Lean reader](../../papers/P1998_Barrett_Westbury_SphericalCategories/Main.lean)

**Theorem 2.9, linear categories over a field.** Start with a rigid linear monoidal category with a spherical pivot. Declare `f ∼ g` when all closures `tr (f ≫ a)` and `tr (g ≫ a)` agree. [Partial trace identities](../../CatLib/TensorCategory/Pivotal/TraceIdeal.lean) make this a congruence stable under tensoring on both sides. The general [monoidal quotient](../../CatLib/CategoryTheory/Monoidal/Quotient.lean) has strong monoidal projection. It carries the projected duals, pivot and [nondegenerate spherical trace](../../CatLib/TensorCategory/Pivotal/SphericalQuotient.lean). In particular, testing against every reverse morphism detects zero in the actual quotient. No assumption of semisimplicity or simplicity of the tensor unit is needed. The [linear quotient](../../CatLib/CategoryTheory/Abelian/TraceQuotient.lean) also inherits finite biproducts when they exist. For an additive spherical input, the [projected unit](../../CatLib/TensorCategory/Pivotal/ProjectedUnit.lean) still has scalar endomorphisms, the Hom spaces stay finite-dimensional and the trace pairing has zero radical on both sides.

<a id="p49"></a>
### 49 · Pavel Etingof and Victor Ostrik, [On semisimplification of tensor categories](https://arxiv.org/abs/1801.04409v4) (2019 revision)

[Lean reader](../../papers/P2019_Etingof_Ostrik_Semisimplification/Main.lean)

**Lemmas 2.2–2.3 and Proposition 2.4.** In a locally finite abelian category over an algebraically closed field, the [trace radical test](../../CatLib/CategoryTheory/Abelian/TraceRadical.lean) reduces to entries between indecomposables. An entry survives exactly when it is an isomorphism onto an object of nonzero dimension. The [linear quotient](../../CatLib/CategoryTheory/Semisimple/TraceQuotient.lean) has these surviving isomorphism classes as its simple classes. The equivalence with graded vector spaces is linear. The tensor product comes from projection as in 48.

The [spherical semisimplification](../../CatLib/TensorCategory/Pivotal/SphericalSemisimplification.lean) is a tensor category with finite semisimple decompositions. It is fusion exactly when the surviving classes form a finite set. This construction allows independent universes for objects, morphisms and scalars. Only the separate graded-vector-space model needs a small set of surviving labels.

**Theorem 2.6.** Start with an additive idempotent-complete rigid category, linear over an algebraically closed field and with finite-dimensional Hom spaces. Assume the left trace kills nilpotents and the left and right dimensions vanish on the same indecomposables. The [entrywise criterion](../../CatLib/CategoryTheory/Linear/KaroubianRadical.lean) compares the two radicals on indecomposable summands. [Duality](../../CatLib/TensorCategory/Pivotal/KaroubianIdeal.lean) exchanges those radicals and reverses tensor products, yielding the two-sided tensor ideal. This argument allows the traces themselves to differ on decomposable objects.

[Lifting idempotents and applying Schur’s lemma](../../CatLib/CategoryTheory/Linear/KaroubianQuotient.lean) produces an abelian semisimple category on the quotient. [Projection](../../CatLib/CategoryTheory/Linear/KaroubianLabels.lean) identifies its simple classes with the surviving indecomposables. The [inherited rigid tensor product](../../CatLib/TensorCategory/Pivotal/KaroubianSemisimplification.lean) makes it a semisimple multitensor category. CatLib reserves the term tensor category for a scalar unit. The [map on unit endomorphisms](../../CatLib/TensorCategory/Pivotal/ProjectedUnit.lean) is bijective, so this convention holds downstairs exactly when it holds upstairs.

**Remarks 2.8(1) and 2.9(2).** [Braidings and symmetry](../../CatLib/CategoryTheory/Monoidal/BraidedQuotient.lean) descend with the projection. A [linear pivotal functor](../../CatLib/TensorCategory/Pivotal/FunctorTransfer.lean) between categories with scalar units pulls back the nilpotent condition and kills only negligible maps. In particular a Hom-finite target gives finite-dimensional Hom spaces in the quotient even for an infinite-dimensional source.

**Proposition 3.15 and Remark 3.17.** A coherent action preserving the pivot [descends to the quotient](../../CatLib/TensorCategory/Equivariantization/Quotient.lean). When the group order is invertible, [averaging](../../CatLib/TensorCategory/Equivariantization/InvariantTrace.lean) compares the radicals and lifts intertwiners. Every object downstairs is a [retract of a projected free orbit](../../CatLib/TensorCategory/Equivariantization/TraceEquivalence.lean). This proves the [linear tensor equivalence](../../CatLib/TensorCategory/Equivariantization/SphericalComparison.lean) between the semisimplification of the equivariantization and the equivariantization of the semisimplification. The [Karoubian statement](../../CatLib/TensorCategory/Equivariantization/Semisimplification.lean) uses the two hypotheses of Theorem 2.6.

**Proposition 3.20, Lemma 3.21 and Corollary 3.22.** For a tensor functor with right adjoint `R`, assume the index `d = dim R(𝟙)` is nonzero and `dim R(V) = d dim V`. [Trace scaling](../../CatLib/CategoryTheory/Linear/TraceScaling.lean) follows from the dimension formula. The [natural projection formula](../../CatLib/TensorCategory/Module/ProjectionNatIso.lean) then proves preservation of dimensions and negligible maps. The [descended functor](../../CatLib/TensorCategory/Pivotal/DimensionScaling.lean) is strong monoidal between spherical quotients. The proof also works without dominance or finiteness of the set of simple classes.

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
