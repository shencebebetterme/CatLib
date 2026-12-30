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

[GaloisSide.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AnabelianGeometry/Foundations/Statements/PurityGLn/GaloisSide.lean)
specifies matrix representations, ramification and roots of geometric Frobenius.
[AdicMatrices](../../CatLib/FusionCategory/Frobenius/AdicMatrices.lean)
and [CurvePlaces](../../CatLib/FusionCategory/Frobenius/CurvePlaces.lean)
translate between these conventions and CatLib's geometric tests on a group.
