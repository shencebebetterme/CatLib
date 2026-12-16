# CatLib

`CatLib` is the shared Lean library for tensor categories, Lie theory, modular functors, and low-rank fusion rings in this repository. Browse [definitions and theorems by topic](#browse-definitions-and-theorems) or follow a source in `books` or `papers`. Run `lake build` to check the library and readers, or `lake build results` to check the theorem index and its dependencies.

For integrating results from another book, paper, or Lean library, follow the [contribution guide](CONTRIBUTION.md).

The [Phase 1 theorem statements and dependencies](Phase1.md) describe the braided fusion category development. The [definitions and theorem audit](CatLib/TwoCategory/Audit/README.md) compares the ordinary and higher category results with their sources and identifies open comparisons.

## Browse definitions and theorems

The [Lean index](results.lean) groups the readers below. To find the assumptions of `FusionCategory k C`, open [Tensor and fusion categories](results/TensorCategories.lean) and hover over `CatLib.FusionCategory` in its `#check` line. Use Go to Definition to jump to the declaration. To check just that reader, run `lake build results.TensorCategories`.

| Area | Lean readers |
| --- | --- |
| Category foundations | [Finite abelian categories](results/FiniteAbelianCategories.lean) · [Tensor and fusion categories](results/TensorCategories.lean) · [Deligne tensor products](results/DeligneTensorProduct.lean) · [Pivotal and ribbon structures](results/PivotalAndRibbon.lean) · [Unitary categories](results/UnitaryCategories.lean) |
| Higher categories | [Bicategories and fusion 2-categories](CatLib/TwoCategory/README.md) · [Paper guide](docs/papers/Higher.md) · [Seven models](Tests/TwoModels.lean) |
| Higher algebra | [Algebras, modules and Morita theory](CatLib/TwoCategory/HigherAlgebra.md) · [Paper guide](docs/papers/HigherAlgebra.md) · [Separable multiplications](Tests/TwoEnveloping.lean) |
| Higher centers | [Braided 2-categories and framed pairings](CatLib/TwoCategory/HigherCenters.md) · [Paper guide](docs/papers/HigherCenters.md) · [Coherent transparency](Tests/TwoTransparency.lean) |
| Higher anyon condensation | [Local modules and the Lagrangian test](CatLib/TwoCategory/HigherCondensation.md) · [Papers 99–100](docs/papers/HigherCondensation.md) · [Applications](Tests/InfluentialHigherCondensation.lean) |
| Pointed fusion 2-categories | [Finite gauge theories](CatLib/TwoCategory/Pointed.md) · [Papers 101–104](docs/papers/PointedHigher.md) · [Cyclic, Klein and permutation examples](CatLib/TwoCategory/Pointed/Examples.lean) |
| Structure of fusion 2-categories | [Dimensions and connectedness](CatLib/TwoCategory/Structural.md) · [Papers 105–108](docs/papers/Structural.md) · [Pointed classification and rigidity](CatLib/TwoCategory/Structural/Rigidity/README.md) |
| Four-dimensional state sums | [10j symbols and partition functions](CatLib/TwoCategory/StateSum.md) · [Papers 109–113](docs/papers/StateSum.md) · [Pointed Pachner moves and sphere calculations](Tests/InfluentialStateSum.lean) |
| Fusion rules and dimensions | [Fusion rings](results/FusionRings.lean) · [Grothendieck rings and FP dimensions](results/GrothendieckRingsAndDimensions.lean) · [Subcategories and gradings](results/FusionSubcategoriesAndGradings.lean) · [Eigenvalues, traces and moments](results/SpectralMethods.lean) · [Arithmetic of dimensions](results/ArithmeticOfDimensions.lean) |
| Centers and modularity | [Central induction](results/CenterInduction.lean) · [Modular categories](results/ModularCategories.lean) · [Modular data](results/ModularData.lean) · [Indicators and congruence](results/IndicatorsAndCongruence.lean) · [Sphericalization](results/Sphericalization.lean) |
| Algebras and modules | [Algebra objects and modules](results/AlgebraObjectsAndModules.lean) · [Anyon condensation](results/AnyonCondensation.lean) · [Categorical Morita theory](results/CategoricalMoritaTheory.lean) |
| Categorical symmetry and Witt theory | [Group actions, reconstruction and gauging](results/CategoricalSymmetry.lean) · [Fusion extensions and obstructions](results/FusionExtensions.lean) · [Witt classes, condensation and central charge](results/Witt.lean) · [Super-Witt group](results/SuperWitt.lean) · [Phase 6 dependencies](Phase6.md) · [Phase 7 dependencies](Phase7.md) |
| Deformations and finiteness | [Davydov–Yetter cochains and rigidity](results/DavydovYetter.lean) · [Ocneanu finiteness](results/OcneanuFiniteness.lean) · [Modular rank-finiteness](results/ModularRankFiniteness.lean) |
| Divisibility and obstructions | [Davydov–Yetter cohomology, divisibility and finiteness](results/RigidityAndFiniteness.lean) · [Schur tests and good reduction](results/CategorificationObstructions.lean) · [Phase 8 dependencies and scope](Phase8.md) |
| Models and classification | [Fusion spaces and recoupling](results/FusionSpaces.lean) · [Concrete fusion categories](results/ConcreteFusionCategories.lean) · [Tambara–Yamagami](results/TambaraYamagami.lean) · [SU(2)ₖ](results/SlTwo.lean) · [WZW categories](results/WZW.lean) · [Pointed and group-theoretical categories](results/PointedAndGroupTheoretical.lean) · [Low-rank fusion rings](results/LowRankFusionRings.lean) |
| Representations and surfaces | [Hopf algebras and quantum groups](results/HopfAndQuantumGroups.lean) · [Lie theory and representations](results/LieAndRepresentationTheory.lean) · [Conformal blocks and modular functors](results/ConformalBlocksAndModularFunctors.lean) |

## Follow a source

Browse the [paper catalog by date, author and title](papers/README.md).

The book indexes import chapters in printed order. Open a chapter at its numbered entry, then follow the Lean identifier to Mathlib or to the proof in CatLib. A reader may also record a conjecture or a statement awaiting proof.

| Source | Lean entry point |
| --- | --- |
| 113 papers on fusion categories, modularity and categorical constructions | [Reading guide and proof coverage](docs/papers/README.md) · [All paper imports](papers.lean) |
| He, Liu and Palcoux, *The Morita class of the Fibonacci Hecke category of type A₃* | [Proof coverage and open steps](papers/P20261212_He_Liu_Palcoux_FibonacciHeckeA3/README.md) · [Lean reader](papers/P20261212_He_Liu_Palcoux_FibonacciHeckeA3/Main.lean) · [Tests](Tests/MoritaClassification.lean) |
| Shen, *A Hierarchy of Fusion Categories by Pivotal Height* | [Theorems A–D and proof choices](papers/P20261216_Shen_PivotalHeight/README.md) · [Lean reader](papers/P20261216_Shen_PivotalHeight/Main.lean) · [Tests](Tests/PivotalHeight.lean) |
| Lin, Wang and Zheng, *Pivotal and spherical structures on fusion categories* | [Proofs and construction of the adjoint algebra](papers/P20261213_Lin_Wang_Zheng_PivotalAndSpherical/README.md) · [Gauss sums](papers/P20261213_Lin_Wang_Zheng_PivotalAndSpherical/Main.lean) · [Symplectic example](papers/P20261213_Lin_Wang_Zheng_PivotalAndSpherical/Impl/Symplectic.lean) · [Order-four cover](papers/P20261213_Lin_Wang_Zheng_PivotalAndSpherical/Impl/Quarter.lean) |
| Burciu, Palcoux and Shen, *Frobenius divisibility for fusion categories and their module categories* (v3) | [Revised results](papers/P20261213_Burciu_Palcoux_Shen_FrobeniusDivisibility/V3.md) · [Hypotheses](papers/P20261213_Burciu_Palcoux_Shen_FrobeniusDivisibility/README.md) · [Lean reader](papers/P20261213_Burciu_Palcoux_Shen_FrobeniusDivisibility/Main.lean) · [Tests](Tests/FrobeniusV3.lean) |
| Etingof, Gelaki, Nikshych and Ostrik, *Tensor Categories* | [Chapter index](books/Etingof_Tensor_Categories/Etingof_Tensor_Categories.lean) |
| Bakalov and Kirillov, *Lectures on Tensor Categories and Modular Functors* | [Chapter index](books/Bakalov_Kirillov_Lectures_on_Tensor_Categories_and_Modular_Functors/Bakalov_Kirillov_Lectures_on_Tensor_Categories_and_Modular_Functors.lean) |
| Kirillov, *An Introduction to Lie Groups and Lie Algebras* | [Chapter index](books/Kirillov_An_Introduction_to_Lie_Groups_and_Lie_Algebras/Kirillov_An_Introduction_to_Lie_Groups_and_Lie_Algebras.lean) |
| Palcoux, with Dong and Plessis for rank four, *Grothendieck rings of complex fusion categories* | [Rank 2](papers/P20261119_Palcoux_GrothendieckRingsRank2/Main.lean), [rank 3](papers/P20261119_Palcoux_GrothendieckRingsRank3/Main.lean), [rank 4](papers/P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4/Main.lean) ([full census](papers/P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4/Impl/Full.lean)). [Proof coverage and source data](docs/papers/GrothendieckRings.md) |

## Use a mathematical result

`import CatLib` opens the [library entry point](CatLib.lean). For work across a subject, use
[`CatLib.TensorCategory`](CatLib/TensorCategory.lean), [`CatLib.FusionCategory`](CatLib/FusionCategory.lean),
[`CatLib.FusionRing`](CatLib/FusionRing.lean), or [`CatLib.Modular`](CatLib/Modular.lean).
[`CatLib.Models`](CatLib/Models.lean) collects constructions and catalogs independently of
[`CatLib.Classification`](CatLib/Classification.lean). Individual modules give narrower imports. See the [arithmetic of dimensions](results/ArithmeticOfDimensions.lean) and [modular rank-finiteness](results/ModularRankFiniteness.lean) readers for the hypotheses of the dimension and conductor estimates.

[Ocneanu finiteness](CatLib/FusionCategory/Finiteness/Categorifications.lean) counts realizations of a fixed based ring up to linear tensor equivalence. [Modular rank-finiteness](CatLib/FusionCategory/Finiteness/RankFiniteness.lean) counts complex modular categories of bounded rank up to linear ribbon equivalence. Its arithmetic proof uses the [included Lean sources for the unit equation theorem](vendor/SubspaceTheorems/README.md).

| Working with | Start here |
| --- | --- |
| Finite abelian and tensor categories | [Finite abelian categories](CatLib/CategoryTheory/Abelian/Finite.lean), [tensor categories](CatLib/TensorCategory/Basic.lean), [duals](CatLib/CategoryTheory/Monoidal/Duality/DualUniqueness.lean) |
| Fusion rules and dimensions | [Table laws](CatLib/FusionRing/Table/Laws.lean), [positive characters and spectral bounds](CatLib/FusionRing/Table/Spectral.lean), [numbering categorical simples](CatLib/FusionCategory/Grothendieck/NumberedFusionTable.lean) |
| Central induction, twists and traces | [Induction](CatLib/FusionCategory/Center/Induction.lean), [character transfer](CatLib/FusionCategory/Center/CharacterTransfer.lean), [higher indicators](CatLib/FusionCategory/Indicators/HigherIndicator.lean) |
| Pivotal structures and sphericalization | [Normalized double-dual lifts](CatLib/TensorCategory/Sphericalization/SphericalCover.lean), [monoidality of the fourth-dual comparison](CatLib/TensorCategory/Sphericalization/FourthDual.lean), [spherical descent for self-dual simples](CatLib/FusionCategory/Sphericalization/Descent.lean) |
| Modular data and conformal blocks | [Verlinde formula](CatLib/Modular/Verlinde.lean), [Hopf-link conventions](CatLib/Modular/HopfLink.lean), [current coinvariants](CatLib/ConformalBlocks/Coinvariants.lean), [surface blocks](CatLib/ModularFunctor/SurfaceBlocks.lean) |
| Müger centralizers and transparent simples | [Centralization under subobjects and quotients](CatLib/CategoryTheory/Monoidal/Centralizer/Closure.lean), [centralizing S-entries](CatLib/TensorCategory/Ribbon/SMatrix.lean), [the modular unit criterion](CatLib/Modular/Centralizer.lean) |
| Dagger norms and spherical traces | [Adjoint and unitary isometries](CatLib/CategoryTheory/Dagger/Norm.lean), [duality and cyclicity of the chosen trace](CatLib/TensorCategory/Pivotal/TraceIdentities.lean) |
| Multiplicity-free recoupling | [The pentagon under vertex rescaling](CatLib/TensorCategory/Recoupling/Pentagon.lean), [application to CatLib recoupling models](CatLib/FusionCategory/FusionChannels/Gauge.lean) |
| Fusion spaces with multiplicities | [Admissible F-matrices](CatLib/FusionCategory/FusionMultiplicity/Symbols.lean), [R-symbol equations](CatLib/FusionCategory/FusionMultiplicity/BraidingSymbols.lean), [coordinates of categorical braidings](CatLib/TensorCategory/Recoupling/HomCoordinates.lean) |
| Ribbon fusion subcategories | [Inherited twists and traces, principal S-block and modularity criterion](CatLib/FusionCategory/ClosedSimpleRibbon.lean) |
| WZW at all levels | [Quantum-group construction](CatLib/Modular/WZW/AllTypes.lean), [labelled category, quantum dimensions, S-matrix and fusion multiplicities](CatLib/Models/WZW/AllTypes.lean), [guide](CatLib/Modular/WZW/README.md) |
| Affine sl₂ at level k | [Modular and unitary categories](CatLib/Models/SlTwo/SU2.lean), [Racah pentagon and hexagon](CatLib/Models/SlTwo/RacahPentagon.lean), [tensor decomposition](CatLib/Models/SlTwo/Realization.lean), [fusion table and spectral dimensions](CatLib/Models/SlTwo/Table.lean), [Verlinde and balancing](CatLib/Models/SlTwo/Verlinde.lean), [even sector](CatLib/Models/SlTwo/EvenFusion.lean), [Fibonacci and Ising phases](CatLib/Models/SlTwo/LowLevels.lean), [low-rank tables](CatLib/Models/SlTwo/Catalog.lean) |
| Tambara–Yamagami categories | [Construction](CatLib/Models/TambaraYamagami/Realization.lean), [classification](CatLib/Models/TambaraYamagami/ClassificationTheorem.lean), [equivalence criterion](CatLib/Models/TambaraYamagami/EquivalenceCriterion.lean), [Frobenius–Perron dimensions](CatLib/Models/TambaraYamagami/CategoricalDimension.lean), [pentagon criterion](CatLib/Models/TambaraYamagami/Pentagon.lean), [cyclic formulas](CatLib/Models/TambaraYamagami/Cyclic.lean), [Ising associator comparison](CatLib/Models/Ising/TambaraYamagami.lean), [rank-three through rank-six catalog identifications](CatLib/Models/TambaraYamagami/Catalog.lean) |
| Lie groups, weights and representations | [Lie groups](CatLib/LieTheory/LieGroups.lean), [Weyl chambers](CatLib/LieTheory/RootSystem/Chambers.lean), [Verma modules](CatLib/LieTheory/HighestWeight/VermaModule.lean), [unitary representations](CatLib/RepresentationTheory/Unitary.lean) |

### Choose a subject import

Use `import CatLib` for the full library. [CatLib.lean](CatLib.lean) lists the subject imports.
Each can be used independently. For a single construction, follow the imports in the subject file to its defining module.

For WZW categories, use [`import CatLib.Models.WZW`](CatLib/Models/WZW.lean).
`CatLib.WZW.W g k` is modular over ℂ for every simple Dynkin type `g` and
every nonnegative integral level `k`. See the [examples](Tests/WZWAllTypes.lean).

For SU(2)ₖ, use [`import CatLib.Models.SlTwo`](CatLib/Models/SlTwo.lean) or the broader
[`import CatLib.Models`](CatLib/Models.lean). Both expose `CatLib.SlTwo.SU2 k` and
`CatLib.SlTwo.SU2.Hilbert k`. General modular theory is available separately through `import CatLib.Modular`.

| Topic | Entry points |
| --- | --- |
| Category theory | [Abelian categories](CatLib/CategoryTheory/Abelian.lean) · [Monoidal categories](CatLib/CategoryTheory/Monoidal.lean) · [Eilenberg–Watts evaluation](CatLib/CategoryTheory/Linear/EilenbergWatts/Evaluation.lean) · [Full Eilenberg–Watts equivalence and balanced tensors](CatLib/CategoryTheory/Linear/EilenbergWatts.lean) |
| Tensor categories | [Finite structure](CatLib/TensorCategory/FiniteStructure.lean) · [Centers](CatLib/TensorCategory/Center.lean) · [Reconstruction](CatLib/TensorCategory/Reconstruction.lean) · [Tannaka theory](CatLib/TensorCategory/Tannaka.lean) · [Gauging](CatLib/TensorCategory/Crossed.lean) |
| Fusion categories | [Braiding and centralizers](CatLib/FusionCategory/Braided.lean) · [Dimensions](CatLib/FusionCategory/Dimension.lean) · [Gradings](CatLib/FusionCategory/Grading.lean) · [Finiteness](CatLib/FusionCategory/Finiteness.lean) · [Witt theory](CatLib/FusionCategory/Witt.lean) |
| Hopf algebras and representations | [Pointed Hopf algebras](CatLib/HopfAlgebra/Pointed.lean) · [Quantum groups](CatLib/HopfAlgebra/Quantum.lean) · [Projective representations](CatLib/RepresentationTheory/Projective.lean) · [Interpolation](CatLib/RepresentationTheory/Interpolation.lean) |

For example, [the grading client](Tests/GradingImports.lean) proves weak integrality and compares isocategorical groups without importing rank-three classification. For the prime-square classification, add `import CatLib.FusionCategory.Grading.PrimeSquareTransfer`.

### Choose a module category import

For an algebra `A : Mon C`, the category `RightModules A.X` carries a **left action** of `C`.
The action sends `(X, M)` to the module with carrier `X ⊗ M.A`. This construction works in
any monoidal category. See the [module category guide](Phase2.md) for the hypotheses of each theorem.

| To work with | Import |
| --- | --- |
| Free modules, the forgetful functor and the action | [`CatLib.TensorCategory.Module.InternalRightModules`](CatLib/TensorCategory/Module/InternalRightModules.lean) |
| Module functors, relative tensor products and reconstruction | [`CatLib.TensorCategory.Module`](CatLib/TensorCategory/Module.lean) |
| Duals, Morita equivalences and induction | [`CatLib.TensorCategory.Module.Duality`](CatLib/TensorCategory/Module/Duality.lean) · [`CatLib.TensorCategory.Module.Morita`](CatLib/TensorCategory/Module/Morita.lean) |
| Canonical algebras, Hochschild cohomology and rigidity | [`CatLib.TensorCategory.Module.Frobenius`](CatLib/TensorCategory/Module/Frobenius.lean) · [`CatLib.TensorCategory.Module.Cohomology`](CatLib/TensorCategory/Module/Cohomology.lean) |
| Algebras in a fusion category without a braiding | [`CatLib.FusionCategory.AlgebraModules`](CatLib/FusionCategory/AlgebraModules.lean) |
| Dual categories, categorical Morita equivalence and relative Deligne products | [`CatLib.FusionCategory.Morita`](CatLib/FusionCategory/Morita.lean) |
| Tensor products of right modules over commutative algebras, local modules and condensation | [`CatLib.FusionCategory.Condensation`](CatLib/FusionCategory/Condensation.lean) |

Other focused entry points cover [pointed categories](CatLib/FusionCategory/Pointed.lean),
[twisted doubles](CatLib/Models/GradedVec/TwistedDouble.lean),
[indicators](CatLib/FusionCategory/Indicators.lean) and
[sphericalization](CatLib/FusionCategory/Sphericalization.lean).

### Choose category hypotheses

Start with `[Category C] [FusionCategory k C]` for a fusion category over a field. This supplies Mathlib's abelian, linear, monoidal and rigid structures, along with finite semisimplicity and the scalar endomorphisms of the unit. The two paths through the following diagram select the same tensor product, duals and scalar action by definitional equality. Arrows point from an assumption to the structure it supplies.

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

Over an algebraically closed field, use `FusionCategory.fpDim k X` for the Frobenius–Perron dimension of an object and `FusionCategory.globalFPDim k C` for the global dimension. The functor `FusionCategory.centralInduction k C` is right adjoint to forgetting the half-braiding. Ordinary and cocycle-twisted graded spaces over a group are pointed tensor categories. When the group is finite, both are pointed fusion categories. [Frobenius–Perron dimension](CatLib/FusionCategory/Dimension/FrobeniusPerron.lean) · [Central induction](CatLib/FusionCategory/Center/Induction.lean) · [Pointed tensor categories](CatLib/TensorCategory/Pointed.lean)

A model with specified ambient instances can prove `IsFusionCategory k C` and package them with `FusionCategory.ofExisting k C`. The predicate also lets one compare two scalar fields on a common tensor product. `PivotalStructure C` and `RibbonStructure C` name individual choices. Use `PivotalCategory C`, `SphericalCategory C` or `RibbonCategory C` when the choice belongs to the category. Sphericality identifies the two pivotal traces on every endomorphism. [Tensor hierarchy](CatLib/TensorCategory/Basic.lean) · [Pivotal hierarchy](CatLib/TensorCategory/Pivotal/Hierarchy.lean) · [Ribbon hierarchy](CatLib/TensorCategory/Ribbon/Hierarchy.lean)

```lean
import CatLib.TensorCategory.Unitary.Modular

open CategoryTheory CatLib

example {C : Type*} [Category* C] [UMTC C] {X Y : C} (f : X ⟶ Y) :
    dagger (dagger f) = f := DaggerCategory.dagger_dagger f

example {C : Type*} [Category* C] [UMTC C] {X : C} (f : X ⟶ X) :
    SphericalCategory.trace f = ((RibbonCategory.ribbon (C := C)).trace f).asHom :=
  RibbonCategory.trace_eq f
```

`PremodularCategory k C` chooses a ribbon on a fusion category. `ModularFusionCategory k C`, also called `ModularTensorCategory k C`, asserts invertibility of its unnormalized categorical S-matrix. The BK reader records the dual-label convention. A numerical modular datum has a separate categorification witness using the inverse categorical twist. [Hopf-link conventions](CatLib/Modular/HopfLink.lean) · [Categorification of modular data](CatLib/Modular/Categorification.lean)

In any UFC, `DualitySolution.exists_positive_standard_rescaling` rescales a given simple pairing to a standard solution. For a unitary ribbon category the twist and braiding are unitary morphisms, and the chosen ribbon trace agrees with the two closures of a standard duality solution on representatives of every simple class. Its positive simple dimensions are the Frobenius–Perron dimensions, giving pseudo-unitarity. In the Fibonacci and Ising models, `standardLinePairing a` divides the vacuum cup by the square root of the simple dimension and multiplies the cap by the same factor. The theorem `standardLinePairing_trace` computes both closures on every endomorphism of the line. [Standard duality solutions](CatLib/TensorCategory/Unitary/SimpleStandardSolution.lean) · [Pseudo-unitarity](CatLib/TensorCategory/Unitary/PseudoUnitary.lean) · [Fibonacci pairings](CatLib/Models/Fibonacci/StandardDuality.lean) · [Ising pairings](CatLib/Models/Ising/StandardDuality.lean) · [Galindo on the positive unitary ribbon](https://arxiv.org/abs/1209.2022)

The five rank-three rows each have a Hilbert category `RankThree.UnitaryCategory a` with a matrix adjoint on its own morphisms. The functor of `RankThree.unitaryEquivalence a` is complex-linear and strong monoidal. For the original Fibonacci and Ising label conventions, use `Fibonacci.HilbertCategory` and `Ising.HilbertCategory` with their `UMTC` instances. Each namespace has a `hilbert_sMatrix` theorem identifying the matrix with its published formula. [Rank-three realizations](CatLib/Models/RankThree/UnitaryRealizations.lean) · [Fibonacci](CatLib/Models/Fibonacci/UnitaryModular.lean) · [Ising](CatLib/Models/Ising/UnitaryModular.lean)

The [hierarchy checks](Tests/CategoryHierarchy) are standalone clients. After building the library, run `lake env lean Tests/CategoryHierarchy/Basic.lean` for superclass inference, equal inheritance paths, and two fields on one carrier. The `Models.lean`, `Pivotal.lean` and `Unitary.lean` clients in that directory check the concrete instances, local choices of pivot, and the generic UMTC interface. The rank-three, Fibonacci and Ising clients check the Hilbert realizations and their normalizations from model-only imports.

### Use a low-rank model in a larger construction

For computations with based rings, import the tables. The [rank-two dimension formula](CatLib/FusionRing/RankTwo/Dimensions.lean) and the [odd-rank subring obstruction](CatLib/FusionRing/RankTwo/OddRank.lean) work directly on structure constants. The three arguments of a table are the left factor, the right factor and the output label. `FusionTable.Contains` requires products in the embedded basis to have no constituents outside its image.

```lean
import CatLib.Models.RankTwo.Tables
import CatLib.Models.RankThree.Tables
import CatLib.FusionRing.Table.Subrings

open CatLib

example (n : ℕ) : (RankTwo.table n).Laws 0 id := RankTwo.table_laws n

def containsIsing {n : ℕ} [NeZero n] (t : FusionTable n) : Prop :=
  t.Contains (RankThree.table .ising)
```

To work with objects, tensor products, or coherence maps, import the construction itself. The [rank-two realizations](CatLib/Models/RankTwo/Realizations.lean) identify the parity and Fibonacci generators in their Grothendieck rings. `RankTwo.parityModel` and `RankTwo.fibonacciModel` also expose them as numbered table realizations. The [rank-three realizations](CatLib/Models/RankThree/Realizations.lean) and [unitary realizations](CatLib/Models/RankThree/UnitaryRealizations.lean) assemble the five models. Each of these modules builds independently of classification. For multiplicities greater than one, the [even E₆ construction](CatLib/Models/EvenE6/Category.lean) uses a summand for each basis index of a fusion space. Its category and its verified multiplication table are available as `CatLib.EvenE6.Category` and `CatLib.EvenE6.categoryTable_eq`.

To identify a new example by its fusion rules, use [`FusionTable.Realization.ofTable`](CatLib/FusionCategory/Grothendieck/TableRealization.lean). Its inputs include a numbering of the simple classes and equality of the computed coefficients with the proposed table. It returns the category together with the basis-preserving identification of its Grothendieck ring.
