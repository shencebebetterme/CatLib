# Using CatLib in Lean

[Project overview](../README.md) · [Results by topic](../results/README.md) · [Paper catalog](../papers/README.md)

[Subject imports](#choose-a-subject-import) · [Constructions](#find-a-construction) · [Module categories](#choose-a-module-category-import) · [Category hypotheses](#choose-category-hypotheses) · [Low-rank models](#use-a-low-rank-model-in-a-larger-construction)

## Choose a subject import

Use `import CatLib` for the [full library](../CatLib.lean), or import just the subject you need.
[Models](../CatLib/Models.lean) and [classification](../CatLib/Classification.lean) have separate entry points
so you can use a construction without importing its classification proof.

For WZW categories, use [`import CatLib.Models.WZW`](../CatLib/Models/WZW.lean).
`CatLib.WZW.W g k` is modular over ℂ for every simple Dynkin type `g` and
every nonnegative integral level `k`. See the [examples](../Tests/WZWAllTypes.lean).

For SU(2)ₖ, use [`import CatLib.Models.SlTwo`](../CatLib/Models/SlTwo.lean) or the broader
[`import CatLib.Models`](../CatLib/Models.lean). Both expose `CatLib.SlTwo.SU2 k` and
`CatLib.SlTwo.SU2.Hilbert k`. General modular theory is available separately through `import CatLib.Modular`.

The [comparison guide](TensorCategoryComparisons.md) lists the hypotheses and parameter conventions
for the [quantum tilting quotient](../results/SlTwo.lean), [Temperley–Lieb](../results/TemperleyLieb.lean)
and [ADE classification](../results/ADEModuleGraphs.lean). It also covers
[generic characters](../results/HopfAndQuantumGroups.lean),
[closed center pairs](../results/CategoricalMoritaTheory.lean) and
[extensions with prescribed lift](../results/FusionExtensions.lean).

| Topic | Entry points |
| --- | --- |
| Category theory | [Abelian categories](../CatLib/CategoryTheory/Abelian.lean) · [Monoidal categories](../CatLib/CategoryTheory/Monoidal.lean) · [Eilenberg–Watts evaluation](../CatLib/CategoryTheory/Linear/EilenbergWatts/Evaluation.lean) · [Full Eilenberg–Watts equivalence and balanced tensors](../CatLib/CategoryTheory/Linear/EilenbergWatts.lean) |
| Tensor categories | [Finite structure](../CatLib/TensorCategory/FiniteStructure.lean) · [Centers](../CatLib/TensorCategory/Center.lean) · [Reconstruction](../CatLib/TensorCategory/Reconstruction.lean) · [Tannaka theory](../CatLib/TensorCategory/Tannaka.lean) · [Gauging](../CatLib/TensorCategory/Crossed.lean) |
| Fusion categories | [Braiding and centralizers](../CatLib/FusionCategory/Braided.lean) · [Dimensions](../CatLib/FusionCategory/Dimension.lean) · [Gradings](../CatLib/FusionCategory/Grading.lean) · [Finiteness](../CatLib/FusionCategory/Finiteness.lean) · [Witt theory](../CatLib/FusionCategory/Witt.lean) |
| Hopf algebras and representations | [Pointed Hopf algebras](../CatLib/HopfAlgebra/Pointed.lean) · [Quantum groups](../CatLib/HopfAlgebra/Quantum.lean) · [Projective representations](../CatLib/RepresentationTheory/Projective.lean) · [Interpolation](../CatLib/RepresentationTheory/Interpolation.lean) |

For example, [the grading client](../Tests/GradingImports.lean) proves weak integrality and compares isocategorical groups without importing rank-three classification. For the prime-square classification, add `import CatLib.FusionCategory.Grading.PrimeSquareTransfer`.

## Finding the shared definitions

For modular data, choose the input first. Given an integral row basis, use
[`ModularDatum.realizable_iff_proper`](../CatLib/Modular/DatumIdeal.lean).
Given a labelled pair of matrices, use
[`ModularDatum.jointRealizable_iff_proper`](../CatLib/Modular/JointIdeal.lean).
For a fixed fusion rule and duality, use
[`Rules.realizesMatrices_iff_proper`](../CatLib/Modular/FixedMultiplicity.lean).
The [guide to conventions and hypotheses](ModularLifts.md) also treats
recognition on a fixed category and lifting symmetries.

Several constructions that used to live in individual applications now
share the following entry points. The names below are relative to `CatLib`.

| Earlier use | Shared construction |
| --- | --- |
| Tensor adjunctions in `Semisimple` and `FusionCategory.HomFinrank` | [`tensorLeftHomLinearEquiv k` and `tensorRightHomLinearEquiv k`](../CatLib/CategoryTheory/Monoidal/Duality/RigidLinear.lean) |
| Maps into or out of a biproduct in those namespaces | [`homBiproductLinearEquiv k X V` and `biproductHomLinearEquiv k V X`](../CatLib/CategoryTheory/Linear/Biproduct.lean) |
| Transporting a marking on `Fin n` with `mapMarking` or `mapAlong` | [`Categorification.transport`](../CatLib/TensorCategory/Semisimple/MarkingTransport.lean) works for any label type. [Ribbon transport](../CatLib/Modular/MarkingTransport.lean) also tracks the two matrices. |
| Reconstructing a split category with an explicit double-dual isomorphism for each simple | `FusionCategory.splitRecouplingPresentation split` takes the splitting alone. See the [fusion space results](../results/FusionSpaces.lean). |
| Multiplicativity in Gauss sums and Witt products | [`TensorCategory.FPdim_map_prod_of_additive`](../CatLib/TensorCategory/Deligne/FPDimension.lean) uses the two additive slices at the units. |
| `RibbonStructure.isModular_iff_isMugerNondegenerate_over` | [`RibbonStructure.isModular_iff_trivialMuger`](../CatLib/Modular/NondegenerateSMatrix.lean) |

For the linear equivalence relations used in braided finiteness arguments,
import [`CatLib.TensorCategory.Ribbon.LinearEquivalence`](../CatLib/TensorCategory/Ribbon/LinearEquivalence.lean).
For exterior products of functors, the [Deligne product index](../results/DeligneTensorProduct.lean)
gives separate tests for fullness, faithfulness and equivalence.

## Find a construction

| Working with | Start here |
| --- | --- |
| Finite abelian and tensor categories | [Finite abelian categories](../CatLib/CategoryTheory/Abelian/Finite.lean), [tensor categories](../CatLib/TensorCategory/Basic.lean), [duals](../CatLib/CategoryTheory/Monoidal/Duality/DualUniqueness.lean) |
| Fusion rules and dimensions | [Table laws](../CatLib/FusionRing/Table/Laws.lean), [positive characters and spectral bounds](../CatLib/FusionRing/Table/Spectral.lean), [numbering categorical simples](../CatLib/FusionCategory/Grothendieck/NumberedFusionTable.lean) |
| Finiteness | [Categorifications of a fixed based ring](../CatLib/FusionCategory/Finiteness/Categorifications.lean), [modular categories of bounded rank](../CatLib/FusionCategory/Finiteness/RankFiniteness.lean), [unit equation theorem](../vendor/SubspaceTheorems/README.md) |
| Central induction, twists and traces | [Induction](../CatLib/FusionCategory/Center/Induction.lean), [character transfer](../CatLib/FusionCategory/Center/CharacterTransfer.lean), [higher indicators](../CatLib/FusionCategory/Indicators/HigherIndicator.lean) |
| Pivotal structures and sphericalization | [Normalized double-dual lifts](../CatLib/TensorCategory/Sphericalization/SphericalCover.lean), [monoidality of the fourth-dual comparison](../CatLib/TensorCategory/Sphericalization/FourthDual.lean), [spherical descent for self-dual simples](../CatLib/FusionCategory/Sphericalization/Descent.lean) |
| Modular data and conformal blocks | [Verlinde formula](../CatLib/Modular/Verlinde.lean), [Hopf-link conventions](../CatLib/Modular/HopfLink.lean), [current coinvariants](../CatLib/ConformalBlocks/Coinvariants.lean), [surface blocks](../CatLib/ModularFunctor/SurfaceBlocks.lean) |
| Müger centralizers and transparent simples | [Centralization under subobjects and quotients](../CatLib/CategoryTheory/Monoidal/Centralizer/Closure.lean), [centralizing S-entries](../CatLib/TensorCategory/Ribbon/SMatrix.lean), [the modular unit criterion](../CatLib/Modular/Centralizer.lean) |
| Dagger norms and spherical traces | [Adjoint and unitary isometries](../CatLib/CategoryTheory/Dagger/Norm.lean), [duality and cyclicity of the chosen trace](../CatLib/TensorCategory/Pivotal/TraceIdentities.lean) |
| Multiplicity-free recoupling | [The pentagon under vertex rescaling](../CatLib/TensorCategory/Recoupling/Pentagon.lean), [application to CatLib recoupling models](../CatLib/FusionCategory/FusionChannels/Gauge.lean) |
| Fusion spaces with multiplicities | [Admissible F-matrices](../CatLib/FusionCategory/FusionMultiplicity/Symbols.lean), [R-symbol equations](../CatLib/FusionCategory/FusionMultiplicity/BraidingSymbols.lean), [coordinates of categorical braidings](../CatLib/TensorCategory/Recoupling/HomCoordinates.lean) |
| Ribbon fusion subcategories | [Inherited twists and traces, principal S-block and modularity criterion](../CatLib/FusionCategory/ClosedSimpleRibbon.lean) |
| WZW at all levels | [Quantum-group construction](../CatLib/Modular/WZW/AllTypes.lean), [labelled category, quantum dimensions, S-matrix and fusion multiplicities](../CatLib/Models/WZW/AllTypes.lean), [guide](../CatLib/Modular/WZW/README.md) |
| Affine sl₂ at level k | [Modular and unitary categories](../CatLib/Models/SlTwo/SU2.lean), [Racah pentagon and hexagon](../CatLib/Models/SlTwo/RacahPentagon.lean), [tensor decomposition](../CatLib/Models/SlTwo/Realization.lean), [fusion table and spectral dimensions](../CatLib/Models/SlTwo/Table.lean), [Verlinde and balancing](../CatLib/Models/SlTwo/Verlinde.lean), [even sector](../CatLib/Models/SlTwo/EvenFusion.lean), [Fibonacci and Ising phases](../CatLib/Models/SlTwo/LowLevels.lean), [low-rank tables](../CatLib/Models/SlTwo/Catalog.lean) |
| Tambara–Yamagami categories | [Construction](../CatLib/Models/TambaraYamagami/Realization.lean), [classification](../CatLib/Models/TambaraYamagami/ClassificationTheorem.lean), [equivalence criterion](../CatLib/Models/TambaraYamagami/EquivalenceCriterion.lean), [Frobenius–Perron dimensions](../CatLib/Models/TambaraYamagami/CategoricalDimension.lean), [pentagon criterion](../CatLib/Models/TambaraYamagami/Pentagon.lean), [cyclic formulas](../CatLib/Models/TambaraYamagami/Cyclic.lean), [Ising associator comparison](../CatLib/Models/Ising/TambaraYamagami.lean), [rank-three through rank-six catalog identifications](../CatLib/Models/TambaraYamagami/Catalog.lean) |
| Lie groups, weights and representations | [Lie groups](../CatLib/LieTheory/LieGroups.lean), [Weyl chambers](../CatLib/LieTheory/RootSystem/Chambers.lean), [Verma modules](../CatLib/LieTheory/HighestWeight/VermaModule.lean), [unitary representations](../CatLib/RepresentationTheory/Unitary.lean) |

## Choose a module category import

For an algebra `A : Mon C`, the category `RightModules A.X` carries a **left action** of `C`.
The action sends `(X, M)` to the module with carrier `X ⊗ M.A`. This construction works in
any monoidal category.

| To work with | Import |
| --- | --- |
| Free modules, the forgetful functor and the action | [`CatLib.TensorCategory.Module.InternalRightModules`](../CatLib/TensorCategory/Module/InternalRightModules.lean) |
| Module functors, relative tensor products and reconstruction | [`CatLib.TensorCategory.Module`](../CatLib/TensorCategory/Module.lean) |
| Duals, Morita equivalences and induction | [`CatLib.TensorCategory.Module.Duality`](../CatLib/TensorCategory/Module/Duality.lean) · [`CatLib.TensorCategory.Module.Morita`](../CatLib/TensorCategory/Module/Morita.lean) |
| Canonical algebras, Hochschild cohomology and rigidity | [`CatLib.TensorCategory.Module.Frobenius`](../CatLib/TensorCategory/Module/Frobenius.lean) · [`CatLib.TensorCategory.Module.Cohomology`](../CatLib/TensorCategory/Module/Cohomology.lean) |
| Algebras in a fusion category without a braiding | [`CatLib.FusionCategory.AlgebraModules`](../CatLib/FusionCategory/AlgebraModules.lean) |
| Dual categories, categorical Morita equivalence and relative Deligne products | [`CatLib.FusionCategory.Morita`](../CatLib/FusionCategory/Morita.lean) |
| Tensor products of right modules over commutative algebras, local modules and condensation | [`CatLib.FusionCategory.Condensation`](../CatLib/FusionCategory/Condensation.lean) |

Other focused entry points cover [pointed categories](../CatLib/FusionCategory/Pointed.lean),
[twisted doubles](../CatLib/Models/GradedVec/TwistedDouble.lean),
[indicators](../CatLib/FusionCategory/Indicators.lean) and
[sphericalization](../CatLib/FusionCategory/Sphericalization.lean).

## Choose category hypotheses

Start with `[Category C] [FusionCategory k C]` for a fusion category over a field. This supplies Mathlib's abelian, linear, monoidal and rigid structures, along with finite semisimplicity and the scalar endomorphisms of the unit. The two paths from `FusionCategory` to `FiniteMultitensorCategory` select the same tensor product, duals and scalar action by definitional equality. Arrows point from an assumption to the structure it supplies.

```mermaid
flowchart TD
    PointedFusionCategory --> PointedTensorCategory --> TensorCategory
    PointedFusionCategory --> FusionCategory
    SymmetricFusionCategory --> BraidedFusionCategory
    UnitaryRibbonFusionCategory --> PseudoUnitaryFusionCategory --> FusionCategory
    FusionCategory --> MultifusionCategory --> FiniteMultitensorCategory
    FusionCategory --> FiniteTensorCategory --> FiniteMultitensorCategory
    FiniteTensorCategory --> TensorCategory
    FiniteMultitensorCategory --> MultitensorCategory
    TensorCategory --> MultitensorCategory
    UMTC --> ModularFusionCategory --> PremodularCategory
    UMTC --> UnitaryRibbonFusionCategory --> UFC --> FusionCategory
    UnitaryRibbonFusionCategory --> UnitaryBraidedFusionCategory --> BraidedFusionCategory
    UnitaryRibbonFusionCategory --> PremodularCategory
    PremodularCategory --> BalancedFusionCategory --> BraidedFusionCategory --> FusionCategory
    BalancedFusionCategory --> BalancedCategory
    PremodularCategory --> SphericalFusionCategory --> PivotalFusionCategory --> FusionCategory
    PremodularCategory --> RibbonCategory --> BalancedCategory
    RibbonCategory --> SphericalCategory --> PivotalCategory
    SphericalFusionCategory --> SphericalCategory
    PivotalFusionCategory --> PivotalCategory
```

Over an algebraically closed field, use `FusionCategory.fpDim k X` for the Frobenius–Perron dimension of an object and `FusionCategory.globalFPDim k C` for the global dimension. The functor `FusionCategory.centralInduction k C` is right adjoint to forgetting the half-braiding. Ordinary and cocycle-twisted graded spaces over a group are pointed tensor categories. When the group is finite, both are pointed fusion categories. [Frobenius–Perron dimension](../CatLib/FusionCategory/Dimension/FrobeniusPerron.lean) · [Central induction](../CatLib/FusionCategory/Center/Induction.lean) · [Pointed tensor categories](../CatLib/TensorCategory/Pointed.lean)

A model with specified ambient instances can prove `IsFusionCategory k C` and package them with `FusionCategory.ofExisting k C`. The predicate also lets one compare two scalar fields on a common tensor product. `PivotalStructure C` and `RibbonStructure C` name individual choices. Use `PivotalCategory C`, `SphericalCategory C` or `RibbonCategory C` when the choice belongs to the category. Sphericality identifies the two pivotal traces on every endomorphism. [Tensor hierarchy](../CatLib/TensorCategory/Basic.lean) · [Pivotal hierarchy](../CatLib/TensorCategory/Pivotal/Hierarchy.lean) · [Ribbon hierarchy](../CatLib/TensorCategory/Ribbon/Hierarchy.lean)

```lean
import CatLib.TensorCategory.Unitary.Modular

open CategoryTheory CatLib

example {C : Type*} [Category* C] [UMTC C] {X Y : C} (f : X ⟶ Y) :
    dagger (dagger f) = f := DaggerCategory.dagger_dagger f

example {C : Type*} [Category* C] [UMTC C] {X : C} (f : X ⟶ X) :
    SphericalCategory.trace f = ((RibbonCategory.ribbon (C := C)).trace f).asHom :=
  RibbonCategory.trace_eq f
```

`PremodularCategory k C` chooses a ribbon on a fusion category. `ModularFusionCategory k C`, also called `ModularTensorCategory k C`, asserts invertibility of its unnormalized categorical S-matrix. The BK reader records the dual-label convention. A numerical modular datum has a separate categorification witness using the inverse categorical twist. [Hopf-link conventions](../CatLib/Modular/HopfLink.lean) · [Categorification of modular data](../CatLib/Modular/Categorification.lean)

In any UFC, `DualitySolution.exists_positive_standard_rescaling` rescales a given simple pairing to a standard solution. For a unitary ribbon category the twist and braiding are unitary morphisms, and the chosen ribbon trace agrees with the two closures of a standard duality solution on representatives of every simple class. Its positive simple dimensions are the Frobenius–Perron dimensions, giving pseudo-unitarity. In the Fibonacci and Ising models, `standardLinePairing a` divides the vacuum cup by the square root of the simple dimension and multiplies the cap by the same factor. The theorem `standardLinePairing_trace` computes both closures on every endomorphism of the line. [Standard duality solutions](../CatLib/TensorCategory/Unitary/SimpleStandardSolution.lean) · [Pseudo-unitarity](../CatLib/TensorCategory/Unitary/PseudoUnitary.lean) · [Fibonacci pairings](../CatLib/Models/Fibonacci/StandardDuality.lean) · [Ising pairings](../CatLib/Models/Ising/StandardDuality.lean) · [Galindo on the positive unitary ribbon](https://arxiv.org/abs/1209.2022)

The five rank-three rows each have a Hilbert category `RankThree.UnitaryCategory a` with a matrix adjoint on its own morphisms. The functor of `RankThree.unitaryEquivalence a` is complex-linear and strong monoidal. For the original Fibonacci and Ising label conventions, use `Fibonacci.HilbertCategory` and `Ising.HilbertCategory` with their `UMTC` instances. Each namespace has a `hilbert_sMatrix` theorem identifying the matrix with its published formula. [Rank-three realizations](../CatLib/Models/RankThree/UnitaryRealizations.lean) · [Fibonacci](../CatLib/Models/Fibonacci/UnitaryModular.lean) · [Ising](../CatLib/Models/Ising/UnitaryModular.lean)

The [hierarchy checks](../Tests/CategoryHierarchy) are standalone clients. After building the library, run `lake env lean Tests/CategoryHierarchy/Basic.lean` for superclass inference, equal inheritance paths, and two fields on one carrier. The `Models.lean`, `Pivotal.lean` and `Unitary.lean` clients in that directory check the concrete instances, local choices of pivot, and the generic UMTC interface. The rank-three, Fibonacci and Ising clients check the Hilbert realizations and their normalizations from model-only imports.

## Use a low-rank model in a larger construction

For computations with based rings, import the tables. The [rank-two dimension formula](../CatLib/FusionRing/RankTwo/Dimensions.lean) and the [odd-rank subring obstruction](../CatLib/FusionRing/RankTwo/OddRank.lean) work directly on structure constants. The three arguments of a table are the left factor, the right factor and the output label. `FusionTable.Contains` requires products in the embedded basis to have no constituents outside its image.

```lean
import CatLib.Models.RankTwo.Tables
import CatLib.Models.RankThree.Tables
import CatLib.FusionRing.Table.Subrings

open CatLib

example (n : ℕ) : (RankTwo.table n).Laws 0 id := RankTwo.table_laws n

def containsIsing {n : ℕ} [NeZero n] (t : FusionTable n) : Prop :=
  t.Contains (RankThree.table .ising)
```

To work with objects, tensor products, or coherence maps, import the construction itself. The [rank-two realizations](../CatLib/Models/RankTwo/Realizations.lean) identify the parity and Fibonacci generators in their Grothendieck rings. `RankTwo.parityModel` and `RankTwo.fibonacciModel` also expose them as numbered table realizations. The [rank-three realizations](../CatLib/Models/RankThree/Realizations.lean) and [unitary realizations](../CatLib/Models/RankThree/UnitaryRealizations.lean) assemble the five models. Each of these modules builds independently of classification. For multiplicities greater than one, the [even E₆ construction](../CatLib/Models/EvenE6/Category.lean) uses a summand for each basis index of a fusion space. Its category and its verified multiplication table are available as `CatLib.EvenE6.Category` and `CatLib.EvenE6.categoryTable_eq`.

To identify a new example by its fusion rules, use [`FusionTable.Realization.ofTable`](../CatLib/FusionCategory/Grothendieck/TableRealization.lean). Its inputs include a numbering of the simple classes and equality of the computed coefficients with the proposed table. It returns the category together with the basis-preserving identification of its Grothendieck ring.

For a prime complex modular category of rank two through five, import
[`CatLib.Classification.Modular.WZW`](../CatLib/Classification/Modular/WZW.lean).
Given `h : r.IsPrimeModular ℂ` and the two rank bounds, `h.wzw_classification lo hi`
returns a unique `a : PrimeModularRule` with a fusion-rule equivalence to `a.model.C`.
The field `a.model.identification` identifies the simple basis with the corresponding
table. [Client examples](../Tests/PrimeModularModels.lean) check the twelve categories,
including the full subcategories used for the integral weights.

</details>
