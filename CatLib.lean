module

-- Analysis
public import CatLib.Analysis.SphericalLaplacian

-- Categories and functors
public import CatLib.CategoryTheory.Abelian.Filtrations
public import CatLib.CategoryTheory.Abelian.QuasiFrobeniusDimension
public import CatLib.CategoryTheory.CoherentFamily
public import CatLib.CategoryTheory.Monoidal.Duality.DualBraiding
public import CatLib.CategoryTheory.Monoidal.Duality.WeakRigidity
public import CatLib.CategoryTheory.Monoidal.MonoidalStrictification
public import CatLib.CategoryTheory.Monoidal.UnitUniqueness
public import CatLib.CategoryTheory.Semisimple.RightAdjoint

-- Commutative algebra
public import CatLib.CommutativeAlgebra.DivisorReduction

-- Conformal blocks
public import CatLib.ConformalBlocks.Coinvariants
public import CatLib.ConformalBlocks.KnizhnikZamolodchikov
public import CatLib.ConformalBlocks.Monodromy
public import CatLib.ConformalBlocks.TangentMarkings

-- Fusion categories and their centers
public import CatLib.FusionCategory.Dimension.FrobeniusPerron
public import CatLib.FusionCategory.Dimension.PseudoUnitary
public import CatLib.FusionCategory.Dimension.CharacterEquality
public import CatLib.FusionCategory.Dimension.GaloisConjugate
public import CatLib.FusionCategory.Dimension.Casimir
public import CatLib.FusionCategory.Center.RestrictionGram
public import CatLib.FusionCategory.Center.InductionMonodromyTrace
public import CatLib.FusionCategory.Indicators.GeneralizedWindingTrace
public import CatLib.FusionCategory.Center.DoubleIndicatorKernel
public import CatLib.FusionCategory.Center.ModularLevel
public import CatLib.FusionCategory.Center.CyclotomicDiagonals
public import CatLib.FusionCategory.Center.WindingOneTwistSymmetry
public import CatLib.FusionCategory.Center.CongruenceTheorem
public import CatLib.FusionCategory.Center.ProjectiveCongruence
public import CatLib.FusionCategory.Center.PrimePowerCongruence
public import CatLib.FusionCategory.Center.Induction
public import CatLib.FusionCategory.FusionCategoryIntegrality
public import CatLib.FusionCategory.FusionTensorPowers
public import CatLib.FusionCategory.Grothendieck.MultifusionRing
public import CatLib.FusionCategory.Grothendieck.NearGroup
public import CatLib.FusionCategory.Grothendieck.TableRealization
public import CatLib.FusionCategory.Indicators.HigherIndicator
public import CatLib.FusionCategory.Indicators.TwistLevelField
public import CatLib.FusionCategory.Indicators.PolynomialInduction
public import CatLib.FusionCategory.Indicators.FourthIndicatorBound
public import CatLib.FusionCategory.Indicators.InvertibleIndicator
public import CatLib.FusionCategory.Indicators.CodegreeConcentration
public import CatLib.FusionCategory.Indicators.GlobalCodegreeMoments
public import CatLib.FusionCategory.Indicators.LocalInductionBounds
public import CatLib.FusionCategory.Indicators.AllOrderMomentBound
public import CatLib.FusionCategory.Indicators.CodegreeAtomBound
public import CatLib.FusionCategory.Indicators.InvolutionMass
public import CatLib.FusionCategory.Indicators.NonunitTraceComplement

-- Based rings and Frobenius–Perron dimension
public import CatLib.FusionRing.PrincipalQuotientBaseChange
public import CatLib.FusionRing.SignedQuotientBasis
public import CatLib.FusionRing.CharacterColumns
public import CatLib.FusionRing.CharacterMoments
public import CatLib.FusionRing.Dimension.CharacterConcentration
public import CatLib.FusionRing.Table.MultiplicityBounds
public import CatLib.FusionRing.Table.CasimirSpectrum
public import CatLib.FusionRing.Table.CharacterConcentration
public import CatLib.FusionRing.CharacterOrthogonality
public import CatLib.FusionRing.Dimension.FPDimFunctoriality
public import CatLib.FusionRing.Dimension.PositiveModulePerron
public import CatLib.FusionRing.Dimension.SmallDimensions
public import CatLib.FusionRing.Grading.AdjointComponents
public import CatLib.FusionRing.Grading.IndexTwoGrading
public import CatLib.FusionRing.PositiveBasisModules
public import CatLib.FusionRing.Table.Laws
public import CatLib.FusionRing.Table.LeftMultiplication
public import CatLib.FusionRing.Table.Spectral
public import CatLib.FusionRing.Table.Subrings

-- Intrinsic global dimensions and sphericality obstructions
public import CatLib.FusionCategory.Sphericalization.DimensionPairSearch
public import CatLib.FusionCategory.Sphericalization.CenterCyclotomicAction
public import CatLib.FusionCategory.Sphericalization.ComplexSignQuotient
public import CatLib.FusionCategory.Sphericalization.IntrinsicGaloisComparison
public import CatLib.FusionCategory.Sphericalization.SignedGaloisField
public import CatLib.FusionCategory.Sphericalization.BalancedSignSector
public import CatLib.FusionCategory.Sphericalization.CyclotomicCodegreeTest
public import CatLib.FusionCategory.Sphericalization.Saturation
public import CatLib.FusionCategory.Sphericalization.AbelianDimensionField
public import CatLib.FusionCategory.Sphericalization.RepresentationCodegrees
public import CatLib.FusionCategory.Sphericalization.QuadraticFourierBounds
public import CatLib.FusionCategory.Sphericalization.PerronTwistAtoms
public import CatLib.FusionCategory.Sphericalization.FullDegreeTwistMeasure
public import CatLib.FusionCategory.Sphericalization.DimensionNormSquare
public import CatLib.FusionCategory.Sphericalization.CenterActionOfTwistSymmetry
public import CatLib.FusionCategory.Sphericalization.IntrinsicConductorBounds
public import CatLib.FusionCategory.Sphericalization.DimensionFieldConductor

-- Hopf algebras and quantum groups
public import CatLib.HopfAlgebra.AntipodeComultiplication
public import CatLib.HopfAlgebra.FiniteDualCoalgebra
public import CatLib.HopfAlgebra.GroupAlgebraIntegral
public import CatLib.HopfAlgebra.GrouplikeLines
public import CatLib.HopfAlgebra.Quantum.FiberGauge
public import CatLib.HopfAlgebra.Quantum.QuantumGroup
public import CatLib.HopfAlgebra.Quantum.UniversalRMatrix

-- Lie groups, Lie algebras and root systems
public import CatLib.LieTheory.AffineCurrents
public import CatLib.LieTheory.EnvelopingAlgebra.Casimir
public import CatLib.LieTheory.HighestWeight.BGG
public import CatLib.LieTheory.HighestWeight.CharacterOperations
public import CatLib.LieTheory.HighestWeight.VermaModule
public import CatLib.LieTheory.HighestWeight.WeylCharacter
public import CatLib.LieTheory.LieGroups
public import CatLib.LieTheory.RootSystem.Chambers
public import CatLib.LieTheory.RootSystem.Classical
public import CatLib.LieTheory.Semisimple

-- Linear algebra
public import CatLib.LinearAlgebra.MomentNumerator
public import CatLib.LinearAlgebra.CliffordPairing
public import CatLib.LinearAlgebra.PositiveTraceDecomposition
public import CatLib.LinearAlgebra.TateLattices

-- Concrete constructions and model tables
public import CatLib.Models.Fibonacci.Modular
public import CatLib.Models.Fibonacci.UnitaryModular
public import CatLib.Models.Fibonacci.StandardDuality
public import CatLib.Models.Ising.Modular
public import CatLib.Models.Ising.UnitaryModular
public import CatLib.Models.Ising.StandardDuality
public import CatLib.Models.FiniteGroupRepresentations.Fusion
public import CatLib.Models.FiniteVectorSpaces.Fusion
public import CatLib.Models.GradedVec.TwistedFusion
public import CatLib.Models.Fibonacci
public import CatLib.Models.FiniteVectorSpaces.Dimension
public import CatLib.Models.GradedVec.ParityTwist
public import CatLib.Models.Ising
public import CatLib.Models.RankFive.Pointed
public import CatLib.Models.RankFour.Dimensions
public import CatLib.Models.RankFour.FibonacciProductUnitary
public import CatLib.Models.RankFour.Pointed
public import CatLib.Models.RankSix.CategoricalBounds
public import CatLib.Models.RankSix.Pointed
public import CatLib.Models.RankSix.Subrings
public import CatLib.Models.RankThree.UnitaryRealizations
public import CatLib.Models.RankTwo.Realizations

-- Modular data
public import CatLib.Modular.HopfLink
public import CatLib.Modular.SignedFourierBounds
public import CatLib.Modular.SlTwo.LevelTwo
public import CatLib.Modular.Verlinde

-- Modular functors
public import CatLib.ModularFunctor.SurfaceBlocks
public import CatLib.ModularFunctor.SurfaceInvariants

-- Number theory
public import CatLib.NumberTheory.DNumberQuotientNorm
public import CatLib.NumberTheory.KroneckerWeber
public import CatLib.NumberTheory.MaclaurinBounds
public import CatLib.NumberTheory.QuadraticIntegerCoordinates
public import CatLib.NumberTheory.QuarticFourier
public import CatLib.NumberTheory.QuarticResolvent
public import CatLib.NumberTheory.ReciprocalField
public import CatLib.NumberTheory.PeriodicTwistMoments
public import CatLib.NumberTheory.ShortFejerBounds
public import CatLib.NumberTheory.TotalPositivity

-- Representations and characters
public import CatLib.RepresentationTheory.ClassOperators
public import CatLib.RepresentationTheory.DoubleCharacters
public import CatLib.RepresentationTheory.Eigenspace
public import CatLib.RepresentationTheory.Unitary

-- Tensor categories, module categories and ribbon structure
public import CatLib.TensorCategory.Braided.Trivalent
public import CatLib.TensorCategory.Ribbon.Hierarchy
public import CatLib.TensorCategory.Unitary.Modular
public import CatLib.TensorCategory.Unitary.PseudoUnitary
public import CatLib.TensorCategory.Unitary.SimpleStandardSolution
public import CatLib.TensorCategory.Basic
public import CatLib.TensorCategory.Equivariantization
public import CatLib.TensorCategory.Exactness.ProjectiveTensorPairing
public import CatLib.TensorCategory.Exactness.TensorImages
public import CatLib.TensorCategory.Module.ExactModuleConverse
public import CatLib.TensorCategory.Module.InternalRightModules
public import CatLib.TensorCategory.Module.ModuleFunctorAdjoints
public import CatLib.TensorCategory.Ribbon.NegligibleMorphisms
public import CatLib.TensorCategory.Ribbon.RibbonPivotal
public import CatLib.TensorCategory.Ribbon.RibbonStructures
public import CatLib.TensorCategory.Ribbon.SimpleDimension

-- Classification by rank
public import CatLib.Classification.RankFour.GradedMultiplicity
public import CatLib.Classification.RankFour.ShortQuadraticChart
public import CatLib.Classification.RankFour.Invertible
public import CatLib.Classification.RankFour.SphericalDescent
public import CatLib.Classification.RankFive.CategoricalBounds
public import CatLib.Classification.RankFour.Moments
public import CatLib.Classification.RankFour.NormalForm
public import CatLib.Classification.RankFour.Signs
public import CatLib.Classification.RankThree.Consequences
public import CatLib.Classification.RankThree.MainTheorem
public import CatLib.Classification.RankTwo.Center.CenterBraiding
public import CatLib.Classification.RankTwo.MainTheorem
public import CatLib.Classification.RankTwo.Pivotal.BraidedPivotBraid
public import CatLib.Classification.RankTwo.SphericalCover.SphericalCoverSection

/-! # CatLib

Mathematics of tensor categories, fusion rings, low-rank models, Lie theory,
and modular functors. Each group of imports below is an entry point for a
subject. Import an individual construction to keep its dependency set small.

* For numbered structure constants, start with `CatLib.FusionRing.Table.Laws`.
  For a categorical realization, use `CatLib.FusionCategory.Grothendieck.TableRealization`.
* `CatLib.Models.RankTwo.Realizations` and `CatLib.Models.RankThree.UnitaryRealizations`
  construct the small models independently of the classification theorems.
* The book chapters and the five paper readers give the corresponding source
  notation and numbering. See `README.md` for their entry points.
-/
