module

-- Analysis
public import CatLib.Analysis.SphericalLaplacian

-- Categories and functors
public import CatLib.CategoryTheory.Semisimple.Deligne
public import CatLib.FusionCategory.DeligneProduct
public import CatLib.CategoryTheory.Abelian.Filtrations
public import CatLib.CategoryTheory.Abelian.QuasiFrobeniusDimension
public import CatLib.CategoryTheory.CoherentFamily
public import CatLib.CategoryTheory.Monoidal.Duality.DualBraiding
public import CatLib.CategoryTheory.Monoidal.Duality.WeakRigidity
public import CatLib.CategoryTheory.Monoidal.MonoidalStrictification
public import CatLib.CategoryTheory.Monoidal.UnitUniqueness
public import CatLib.CategoryTheory.Semisimple.RightAdjoint
public import CatLib.CategoryTheory.Dagger.Norm
public import CatLib.CategoryTheory.Monoidal.Centralizer.Closure
public import CatLib.FusionCategory.MugerCentralizer
public import CatLib.FusionCategory.Dimension.MugerDecomposition
public import CatLib.FusionCategory.Dimension.Join
public import CatLib.FusionCategory.Dimension.CentralizerFormula
public import CatLib.FusionCategory.Center.RelativeAdjunction
public import CatLib.FusionCategory.MugerDoubleCentralizer
public import CatLib.Modular.MugerCriterion

-- Commutative algebra
public import CatLib.CommutativeAlgebra.DivisorReduction

-- Conformal blocks
public import CatLib.ConformalBlocks.Coinvariants
public import CatLib.ConformalBlocks.KnizhnikZamolodchikov
public import CatLib.ConformalBlocks.Monodromy
public import CatLib.ConformalBlocks.TangentMarkings

-- Fusion categories and their centers
public import CatLib.FusionCategory

-- Based rings and Frobenius–Perron dimension
public import CatLib.FusionRing

-- Hopf algebras and quantum groups
public import CatLib.HopfAlgebra.AntipodeComultiplication
public import CatLib.HopfAlgebra.FiniteDualCoalgebra
public import CatLib.HopfAlgebra.GroupAlgebraIntegral
public import CatLib.HopfAlgebra.GrouplikeLines
public import CatLib.HopfAlgebra.Quantum.FiberGauge
public import CatLib.HopfAlgebra.Quantum.QuantumGroup
public import CatLib.HopfAlgebra.Quantum.TwistedDoubleR
public import CatLib.Models.GradedVec.Twist.DoubleAssociator
public import CatLib.Models.GradedVec.Twist.DoubleVerlinde
public import CatLib.Models.GradedVec.Twist.DoubleTMatrix
public import CatLib.Models.GradedVec.Twist.DoubleSubcategoryClassification
public import CatLib.Models.GradedVec.Twist.DoubleLagrangian
public import CatLib.GroupTheory.EtaleEquivariance
public import CatLib.Models.GradedVec.Twist.EtaleLocalCenter
public import CatLib.Models.GradedVec.Twist.EtaleFullCenter
public import CatLib.Models.GradedVec.Twist.TwinConjugation
public import CatLib.Models.GradedVec.Twist.TwinMultiplicity
public import CatLib.Models.GradedVec.Twist.TwinMaximality
public import CatLib.Models.GradedVec.Twist.TwinSubLagrangian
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
public import CatLib.Models

-- Modular data
public import CatLib.Modular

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
public import CatLib.TensorCategory

-- Classification by rank
public import CatLib.Classification

/-! # CatLib

Mathematics of tensor categories, fusion rings, low-rank models, Lie theory,
and modular functors. The subject imports above can also be used independently.
Import an individual construction to keep its dependency set small.

* For numbered structure constants, start with `CatLib.FusionRing.Table.Laws`.
  For a categorical realization, use `CatLib.FusionCategory.Grothendieck.TableRealization`.
* `CatLib.Models.RankTwo.Realizations` and `CatLib.Models.RankThree.UnitaryRealizations`
  construct the small models independently of the classification theorems.
* The book chapters and the five paper readers give the corresponding source
  notation and numbering. See `README.md` for their entry points.
-/
