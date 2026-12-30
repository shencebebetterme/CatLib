# CatLib results

[Project overview](../README.md) · [Papers by author and date](../papers/README.md) · [Import guide](../docs/UsingCatLib.md) · [All subject imports](../results.lean) · [Quantum topology theorem comparison](QuantumTopologyScope.md)

## Start with a question

| Question | Lean entry point | What to inspect |
| --- | --- | --- |
| Can these matrices come from a modular category? | [Modular data](ModularData.lean) | `realizable_iff_proper` turns a datum with integral fusion rules into one ideal. [Compare the raw-matrix test](../docs/ModularLifts.md#recognition-by-matrix-equations). |
| Can a group of label permutations act on the category? | [Coherent actions](../CatLib/Modular/ActionObstruction.lean) | `actionLifts_iff_zero_mem` tests all splittings, including when distinct autoequivalences induce the same permutation. |
| Can a given tensor functor be made unitary? | [Unitary categories](UnitaryCategories.lean) | `unique_positive_conjugation` gives the unique positive correction between unitary fusion categories. |
| How many ways can one condensation factor through another? | [Condensation in stages](CondensationChains.lean) | [Comparison maps and their fibers](../docs/CondensationChains.md#comparing-quotients-over-a-fixed-source) turn factorization of braided quotients into algebra maps and give exact counts for weakly terminal targets. |
| What survives categorical Morita equivalence? | [Witt theory](Witt.lean) | `UnitaryModel.center_iff` detects unitarizability on the center. [Compare this with unitarizability of a Witt class](../docs/UnitaryWitt.md). |
| How many multiplication tables occur in ranks two through five? | [Realizations](../CatLib/Classification/RankFive/Realizations.lean) | `ruleClasses` matches the quotient by relabeling with a catalog. `rule_count` counts it. `unitaryRealization` constructs every entry. |
| Can a single object encode a whole 2-category? | [Reconstruction](../CatLib/TwoCategory/Reconstruction.lean) | `reconstructionAtSimple` constructs the biequivalence from any simple object in the connected case. |

## Use the index

The subject files below are Lean readers. Hover over a name after `#check` to see
all hypotheses. Use **Go to Definition** to open the proof, then import its module
in your own file. The [rank-three example](../Tests/Readme.lean) combines a sharp
dimension bound with a multiplicity criterion in a short proof.

For comparisons between models, the [tensor category guide](../docs/TensorCategoryComparisons.md)
records exactly which structures each equivalence preserves.

[Foundations](#foundations) · [Fusion rules](#fusion-rules-and-dimensions) · [Modularity](#centers-and-modularity) · [Morita theory](#modules-symmetry-and-witt-theory) · [Finiteness](#rigidity-and-finiteness) · [Models](#models-and-classification) · [Representations](#representations-and-surfaces) · [Higher categories](#higher-categories-and-topology)

## Foundations

| Subject | What to look for |
| --- | --- |
| [Finite abelian categories](FiniteAbelianCategories.lean) | Simple objects, projective generators and semisimple reconstruction |
| [Tensor and fusion categories](TensorCategories.lean) | Fusion axioms, rigidity, finite tensor structure and transport along equivalences |
| [Deligne tensor products](DeligneTensorProduct.lean) | External products, equivalence of matrix functors, ribbon twists and dimensions |
| [Pivotal and ribbon structures](PivotalAndRibbon.lean) | Left and right traces, twists and sphericality in categories and bicategories |
| [Unitary categories](UnitaryCategories.lean) | Positive normalization of tensor functors, unitary module categories and simultaneous unitarization of diagrams |
| [Unitary strictification](UnitaryStrictification.lean) | Positive pivotal traces and strict C*-models |

## Fusion rules and dimensions

| Subject | What to look for |
| --- | --- |
| [Fusion rings](FusionRings.lean) | Based rings, structure constants and positive characters |
| [Grothendieck rings and dimensions](GrothendieckRingsAndDimensions.lean) | From simple objects to a numbered multiplication table and its Frobenius–Perron dimensions |
| [Subcategories and gradings](FusionSubcategoriesAndGradings.lean) | The adjoint subcategory, universal grading group and upper central series |
| [Classification by dimension](DimensionAndSolvability.lean) | The Ising exception at dimension four, prime-power nilpotence and the categorical Burnside theorem |
| [Spectral methods](SpectralMethods.lean) | Bounds from eigenvalues, traces and moments |
| [Arithmetic of dimensions](ArithmeticOfDimensions.lean) | Galois action, formal codegrees, d-numbers and divisibility criteria |
| [Frobenius divisibility and indices](FrobeniusDivisibility.lean) | Hypotheses of the general reduction, local masses, the seven subcategory indices up to five and the Jones spectrum |
| [Subfactors](Subfactors.lean) | Finite-index bases, the Jones index and values below four |

## Centers and modularity

| Subject | What to look for |
| --- | --- |
| [Central induction](CenterInduction.lean) | The right adjoint to the forgetful functor from the Drinfeld center |
| [Modular categories](ModularCategories.lean) | Müger’s double centralizer and decomposition theorems, nondegeneracy and modularity of centers |
| [Modular data](ModularData.lean) | [Realization at arbitrary rank and lifting symmetries](../docs/ModularLifts.md), Hopf links, Gauss sums and Verlinde formulas |
| [Indicators and congruence](IndicatorsAndCongruence.lean) | Frobenius–Schur exponents, twist levels and kernels of modular representations |
| [Sphericalization](Sphericalization.lean) | Constructing spherical covers and detecting obstructions to descent |
| [Pivotal height](PivotalHeight.lean) | Minimum slope order, root covers, modular data and rank bounds. See also [simultaneous realization](../papers/P20261216_Shen_PivotalHeight/Impl/Simultaneous.lean) and [small ranks](../papers/P20261216_Shen_PivotalHeight/README.md#small-ranks-in-section-10) |

## Modules, symmetry and Witt theory

| Subject | What to look for |
| --- | --- |
| [Algebra objects and modules](AlgebraObjectsAndModules.lean) | Internal Homs, module actions and reconstruction from a separator |
| [Anyon condensation](AnyonCondensation.lean) | Local modules, their dimension and the Lagrangian criterion |
| [Condensation in stages](CondensationChains.lean) | [Indices, chain lifting, dominant functors and subgroup restriction](../docs/CondensationChains.md) |
| [Categorical Morita theory](CategoricalMoritaTheory.lean) | Dual categories, invertible bimodules and the bijection between nonzero semisimple bimodule classes and closed center-pair classes |
| [Categorical symmetry](CategoricalSymmetry.lean) | Group actions, graded centers with finite components, Tannakian reconstruction, de-equivariantization and gauging |
| [Fusion extensions](FusionExtensions.lean) | Graded extensions, the universal fourth obstruction and the H³ torsor at a fixed lift |
| [Witt group](Witt.lean) | Centers, condensation and the unique completely anisotropic representative |
| [Super-Witt group](SuperWitt.lean) | Base change to super vector spaces and minimal extensions |

## Rigidity and finiteness

| Subject | What to look for |
| --- | --- |
| [Rigidity and finiteness](RigidityAndFiniteness.lean) | Ocneanu rigidity, categorical Lagrange and Cauchy theorems, finiteness of braidings |
| [Davydov–Yetter cohomology](DavydovYetter.lean) | Cochains, deformation theory and vanishing in positive degrees |
| [Ocneanu finiteness](OcneanuFiniteness.lean) | Finitely many categorifications of a fixed based ring, tensor functors and module categories |
| [Modular rank-finiteness](ModularRankFiniteness.lean) | Finitely many ribbon classes at bounded rank via a unit equation |
| [Categorification obstructions](CategorificationObstructions.lean) | Schur tests and good reduction |

## Models and classification

| Subject | What to look for |
| --- | --- |
| [Fusion spaces](FusionSpaces.lean) | Recoupling and braiding with multiplicities, reconstruction, changes of basis and polynomial equations over field extensions |
| [Concrete fusion categories](ConcreteFusionCategories.lean) | Fibonacci, Ising and even E₆ models with explicit tensor rules |
| [Tambara–Yamagami categories](TambaraYamagami.lean) | Construction, classification and tensor equivalence |
| [Quantum sl₂ and SU(2)ₖ](SlTwo.lean) | The generic Laurent character ring, Clebsch–Gordan decompositions and the principal tensor equivalence at every positive level |
| [Temperley–Lieb](TemperleyLieb.lean) | Jones–Wenzl simples, the comparison with tilting modules and the loop sign obstruction |
| [ADE module graphs](ADEModuleGraphs.lean) | Existence and uniqueness of SU(2) module categories and connected étale algebras, including the exceptional levels |
| [WZW categories](WZW.lean) | All simple Lie types, Weyl modules, trace quotients, Kac–Walton fusion and positive pairings |
| [Pointed and group-theoretical categories](PointedAndGroupTheoretical.lean) | Graded spaces, twisted doubles, module categories and their centers |
| [Low-rank fusion rings](LowRankFusionRings.lean) | [All 39 tables in ranks two through five](../CatLib/Classification/RankFive/Realizations.lean), prime modular models and restrictions in rank six |

The [exhaustive rank-four census](../papers/P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4/Impl/Full.lean)
is a separate build. It supplies `classification_of_rank_four` and `rank_four_sharp_bounds`.
See the [coverage guide](../docs/papers/GrothendieckRings.md) for the build command and theorem scope.

## Representations and surfaces

| Subject | What to look for |
| --- | --- |
| [Braid groups](BraidGroups.lean) | Artin action, word problem, Garside and band normal forms, linearity and the Markov trace |
| [Hopf algebras and quantum groups](HopfAndQuantumGroups.lean) | Finite duals, twists, universal R-matrices, generic representation rings, quantum Frobenius and Steinberg decomposition |
| [Hopf cohomology](HopfCohomology.lean) | Yoneda products, graded centrality, finite generation for cocommutative Hopf algebras and quantum linear spaces |
| [Reconstruction](Reconstruction.lean) | Fiber functors, coends, weak and quasi-Hopf reconstruction, Nichols–Zoeller and Larson–Radford |
| [Lie and representation theory](LieAndRepresentationTheory.lean) | Lie groups, highest weights, Weyl characters and compact group representations |
| [Conformal blocks and modular functors](ConformalBlocksAndModularFunctors.lean) | Coinvariants, sewing, framed spheres, weighted torus actions and surgery normalizations |
| [Topological field theory](TopologicalFieldTheory.lean) | Boundary theories, torus invariants and finite gauge theory |

## Higher categories and topology

| Subject | What to look for |
| --- | --- |
| [Fusion 2-categories](FusionTwoCategories.lean) | Strictification, 2Vect, reconstruction from a generator and loops at the unit |
| [Components and dimensions](FusionTwoStructure.lean) | Biequivalence cancellation, tensor translation, connectedness, dimensions and pointed rigidity |
| [Higher Morita theory](HigherMoritaTheory.lean) | Algebras in 2Vect, evaluation on regular modules and ordered Morita equivalences |
| [Higher centers](HigherCenters.lean) | Braided Gray monoids, loop obstructions, transparency and framed pairings |
| [Higher anyon condensation](HigherCondensation.lean) | Local modules, braided module categories and the criterion for equivalence with 2Vect |
| [Pointed fusion 2-categories](PointedFusionTwoCategories.lean) | Fourth cohomology, higher twisted doubles, flux sectors and boundaries |
| [Four-dimensional state sums](FourDimensionalStateSums.lean) | 10j contractions, pointed Pachner invariance, the sphere value and transfer matrices |

See the [higher category guide](../CatLib/TwoCategory/README.md) and [theorem audit](../CatLib/TwoCategory/Audit/README.md)
for conventions, model-specific results and open comparisons.

## Check the index

Run `lake build results` for the full index or `lake build results.HigherCenters` for one topic.
When adding a reader, link it here and import it in [results.lean](../results.lean).
The [contribution guide](../CONTRIBUTION.md) explains how to keep reusable proofs and source-specific statements connected.
