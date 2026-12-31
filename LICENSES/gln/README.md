# Adaptations from gln

CatLib adapts arguments from [constantterm/gln](https://github.com/constantterm/gln/tree/9924a353b78b2920c20fdf585ae0e302d6206451) under its [Apache 2.0 license](LICENSE).

## Cluster turns

* [Part09.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/GrothendieckTeichmuller/ProfiniteGroups/ProfiniteCompletion/Part09.lean) defines rotation about a center, proves injectivity and uses two half rotations to compute a turn. [ClusterRotation](../../CatLib/BraidGroup/Configuration/ClusterRotation.lean) and [BlockRotation](../../CatLib/BraidGroup/Configuration/BlockRotation.lean) adapt this construction to CatLib's paths and its Artin presentation.
* [ArtinPart02.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/GrothendieckTeichmuller/GroupTheory/ArtinCoxeter/ArtinPart02.lean) enumerates the chosen labels first. [ClusterBraids](../../CatLib/FusionCategory/Frobenius/ClusterBraids.lean) adapts that enumeration and proves conjugacy for the discrete Artin group.

## Coefficient fields

* [PadicComplexIsomorphism.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Reciprocity/RegularWeight/FieldTheory/AuxiliaryFields/PadicComplexIsomorphism.lean) computes the cardinality of the algebraic closure of the p-adic numbers. [Steinitz.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/ForMathlib/Field/Automorphism/Steinitz.lean) extends embeddings by choosing transcendence bases. [PadicCoefficients](../../CatLib/FusionCategory/Frobenius/PadicCoefficients.lean) combines these arguments for a common countable base field.
* [CompatiblePrimes.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/GaussianModel/SteinbergRankThree/Shimura/DecompositionGroups/CompatiblePrimes.lean) realizes primes by embeddings into the algebraic closure of the p-adic numbers. [AdicEmbeddings](../../CatLib/FusionCategory/Frobenius/AdicEmbeddings.lean) adapts the norm and conjugacy arguments to a finite normal closure and proves the unit-ball criterion in the trace field.

## Profinite groups

[FinitelyGenerated.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/CoveringTowers/Profinite/FinitelyGenerated.lean)
and [Profinite.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/TeichmullerForms/LGroup/Profinite.lean)
use finitely many generators to control continuous maps to finite groups.
[ProfiniteAction](../../CatLib/FusionCategory/Frobenius/ProfiniteAction.lean) adapts this argument to
extend a discrete action through profinite completion, using the induced
permutations of the finite sets of homomorphisms.

[ProPrimeElements.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/PadicSection/EigenvalueCount/ProPrimeElements.lean)
extracts a pro-prime part of a Galois element by compactness.
[PrimeToKernel](../../CatLib/FusionCategory/Frobenius/PrimeToKernel.lean) adapts this argument
to lift a nontrivial prime-order class in a finite quotient of an
arbitrary profinite group and deduces a kernel criterion for specialization.

The adapted proofs use CatLib's pinned dependencies. No gln build or additional Lake package is required.

## Function fields

[ResidueAlgebraic.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/Foundations/Valuations/DecompositionGroup/ResidueAlgebraic.lean)
normalizes a polynomial by a coefficient of largest valuation.
[AlgebraicPlaces](../../CatLib/FusionCategory/Frobenius/AlgebraicPlaces.lean)
adapts the argument to algebraic extensions with a prescribed field
of reduced coefficients. This handles both the horizontal and vertical
valuation rings of the marked line.

[AutomorphismGroupCompact.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/Foundations/FundamentalGroups/LevelZeroDatum/AutomorphismGroupCompact.lean)
passes through the perfect closure to prove compactness.
[PerfectDecomposition](../../CatLib/FusionCategory/Frobenius/PerfectDecomposition.lean)
adapts the argument to an arbitrary algebraic closure and proves conjugacy
of the places over a marked point even for imperfect function fields.

[GaloisSide.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/Foundations/Statements/PurityGLn/GaloisSide.lean)
specifies matrix representations, ramification and roots of geometric Frobenius.
[AdicMatrices](../../CatLib/FusionCategory/Frobenius/AdicMatrices.lean)
and [CurvePlaces](../../CatLib/FusionCategory/Frobenius/CurvePlaces.lean)
translate between these conventions and CatLib's geometric tests on a group.

## Optional proof integration

The [checker](../../integrations/gln/README.md) reads gln at the same
revision and compiles the needed modules in a separate directory.
[lean435.patch](../../integrations/gln/lean435.patch) records changes
for Lean 4.35 and CatLib's Mathlib. The changes include API names,
coercions, namespace qualification, and the depth of extensionality
tactics. The upstream code and patch are covered by the
[Apache 2.0 license](LICENSE).

[Euler](../../integrations/gln/Euler.lean) adapts the comparison between
the two conventions for power sums in
[FunctionFieldPoleBound/Main.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/Foundations/LFunctions/FunctionFieldPoleBound/Main.lean).
[RankinBounds](../../integrations/gln/RankinBounds.lean) adapts the
argument for the zeros of a tensor product in
[FunctionField/Part02.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/Foundations/GaloisRepresentations/FunctionField/Part02.lean).
The new bounds use a fixed auxiliary point and the degree of the
constant rank-one system to treat a varying family of curves.

[Blocks](../../integrations/gln/Blocks.lean) adapts the block determinant
argument in [DirectSums.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/Results/Clauses/AbelianVarieties/Representations/DirectSums.lean).
[Twist](../../integrations/gln/Twist.lean) adapts the constant-field
and eigenvalue arguments of [CommonElement.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/Foundations/GaloisRepresentations/FunctionFieldBaseChange/CommonElement.lean)
and [AutomorphismDegree.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/Foundations/FundamentalGroups/TowerInstance/AutomorphismDegree.lean).
Here the determinant controls the new adic norm of a scalar twist.

[InertiaSums](../../integrations/gln/InertiaSums.lean) uses the comparison
of local factors in [Part01.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/Foundations/GaloisRepresentations/Weights/Part01.lean).
[ZetaGenus](../../integrations/gln/ZetaGenus.lean) adapts the decomposition
of a sum over places from [LocalFactorRoots.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/Foundations/GaloisRepresentations/Weights/LocalFactorRoots.lean)
to remove the punctures from the complete curve formula.

[CurveCocycles](../../integrations/gln/CurveCocycles.lean) uses the
cohomology conventions of [Corestriction.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/Foundations/TraceFormula/CocycleTrace/Corestriction.lean).
[CurveSeries](../../integrations/gln/CurveSeries.lean) uses the local
polynomial identity from [LocalFactorRoots.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/Foundations/GaloisRepresentations/Weights/LocalFactorRoots.lean).
[FiberTrace](../../integrations/gln/FiberTrace.lean) adapts the
finiteness argument in [FiniteImageExtension.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/Foundations/LFunctions/Duality/FiniteImageExtension.lean).
[MixedBounds](../../integrations/gln/MixedBounds.lean) adapts
the argument bounding constant twists in [Part05.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/Foundations/GaloisRepresentations/Weights/Part05.lean)
to deduce bounds on the zeros from one place.

[TeichmullerPairs](../../integrations/gln/TeichmullerPairs.lean) retains the
cyclotomic character and the action of a field automorphism in the
[assembly](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/GrothendieckTeichmuller/Assembly/GrothendieckTeichmuller/Main.lean)
and [cover arguments](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/GrothendieckTeichmuller/Statements/GaloisAction/Part03.lean).
[BraidAction](../../integrations/gln/BraidAction.lean) adapts the
[closed subgroup argument](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/GrothendieckTeichmuller/GroupTheory/BraidRelations/Action.lean)
to the full braid group. [LocalFrobenius](../../integrations/gln/LocalFrobenius.lean)
adapts the [residue calculation](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/Foundations/LocalFields/FrobeniusLift/Reduction.lean)
to a lift of the first power of Frobenius.

## Geometric residues

[SectionResidues](../../integrations/gln/SectionResidues.lean) uses
representatives as in [FrobeniusFixedCharacters.chr](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/Foundations/FundamentalGroups/InvariantCharacters/FrobeniusFixedCharacters.lean).
[TowerResidues](../../integrations/gln/TowerResidues.lean) adapts the basis
selection from `FrobeniusFixedCharacters.bas` and keeps the residue
condition at every finite level. [CurveResidues](../../integrations/gln/CurveResidues.lean)
adapts [Vanishing₂.core](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/Foundations/FundamentalGroups/InvariantCharacters/Vanishing.lean) to one distinguished
geometric orbit, retaining the cyclic-cover residue relation.

## Inertia in higher dimension

[ResidueArcs](../../integrations/gln/ResidueArcs.lean) uses the generic
smoothness argument from [GenericSmoothness.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/Foundations/FundamentalGroups/BranchLocusPurity/GenericSmoothness.lean).
[DivisorFrobenius](../../integrations/gln/DivisorFrobenius.lean)
combines the arguments of [WildIsProP.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/Foundations/Valuations/WildInertia/WildIsProP.lean),
[InertiaLemmas.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/Foundations/FundamentalGroups/Cusps/InertiaLemmas.lean)
and [Centre.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/Foundations/Valuations/Specialization/Centre.lean)
to treat Frobenius at a point of a divisor in arbitrary dimension.

[DivisorialKummer](../../integrations/gln/DivisorialKummer.lean)
adapts the valuation argument in
[DivisorialInertia.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/Foundations/FundamentalGroups/BranchLocusPurity/DivisorialInertia.lean)
to retain the principal center. [PointKummer](../../integrations/gln/PointKummer.lean)
and [RootLocalization](../../CatLib/FusionCategory/Frobenius/RootLocalization.lean)
adapt the local factorization and the standard étale presentation from
[KummerCover.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/Foundations/FundamentalGroups/BranchLocusPurity/KummerCover.lean)
to the chosen point and the minimal polynomial of a separating element.

## Purity for cyclic systems

[SimpleNormalization](../../integrations/gln/SimpleNormalization.lean)
adapts the comparison with the rank-one determinant on an affine chart
from [Degree.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/Foundations/GaloisRepresentations/FiniteDeterminantTwist/Degree.lean).
Using the whole irreducible system gives an equality of matrices that
can be used at ramified points.

[WordPentagon](../../integrations/gln/WordPentagon.lean) adapts the lift
of the three Artin generators in
[Cabling.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/GrothendieckTeichmuller/GroupTheory/BraidRelations/Cabling.lean)
to a profinite group and expresses the five terms using double crossings.

[PencilPartners](../../integrations/gln/PencilPartners.lean) retains the
polynomial equivariance from the
[Teichmüller assembly](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/GrothendieckTeichmuller/Assembly/GrothendieckTeichmuller/Main.lean).
[SpecifiedBraids](../../integrations/gln/SpecifiedBraids.lean) keeps the action
on all Artin generators in the construction of the
[pure action](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/GrothendieckTeichmuller/GroupTheory/BraidRelations/Part06.lean).
[PencilTower](../../integrations/gln/PencilTower.lean) links it to the
[moduli action](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/GrothendieckTeichmuller/ProfiniteGroups/GrothendieckTeichmuller/Part02.lean)
with the same [Artin identification](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/GrothendieckTeichmuller/ProfiniteGroups/GrothendieckTeichmuller/Part03.lean)
for each Grothendieck–Teichmüller pair.

## Modular cusp forms

[ModularRepresentatives](../../integrations/gln/ModularRepresentatives.lean)
uses the pairing in
[AdelicFourier/Part01.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/Foundations/HarmonicAnalysis/AdelicFourier/Part01.lean)
to prove invertibility of the cardinality of the representative sets.
[ModularSupport](../../integrations/gln/ModularSupport.lean) and the
vanishing lemma adapt
[FiniteSupport.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/Foundations/AutomorphicForms/CuspFormsGLn/FiniteSupport.lean)
using the finite cusp sum for general coefficient fields.
[ModularValues](../../integrations/gln/ModularValues.lean) uses
[ReductionTheory/Part01.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/Foundations/Adeles/ReductionTheory/Part01.lean)
to pass from degree classes to values, translating by powers of a
central uniformizer.

## Relative cohomology

[RelativeTrace](../../integrations/gln/RelativeTrace.lean) adapts
the row-cocycle argument of [Cocycles.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/Foundations/EtaleCohomology/Pushforward/Cocycles.lean)
to the action on the quotient by coboundaries.
[RelativeSpreading](../../integrations/gln/RelativeSpreading.lean) adapts
[RelativeCurve.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/Foundations/EtaleCohomology/Pushforward/RelativeCurve.lean)
to retain lifts of inertia and Frobenius on the total space.
