/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 00:10:56 +08:00
-/
module

public import CatLib.FusionCategory.Unitarity.StrictModular

-- Module categories, Morita theory and condensation
public import CatLib.FusionCategory.AlgebraBlocks
public import CatLib.FusionCategory.AlgebraModules
public import CatLib.FusionCategory.Morita
public import CatLib.FusionCategory.Condensation
public import CatLib.FusionCategory.NearIntegral.Group
public import CatLib.FusionCategory.NearIntegral.Adjoint
public import CatLib.FusionCategory.OddSquarefree.Index
public import CatLib.FusionCategory.Pointed
public import CatLib.FusionCategory.Braid.Metaplectic
public import CatLib.FusionCategory.Braid.OddMetaplectic
public import CatLib.FusionCategory.Braid.FusionSpaces
public import CatLib.FusionCategory.Braid.Muger
public import CatLib.FusionCategory.Braid.Fibonacci
public import CatLib.FusionCategory.Grading.DeligneSolvable
public import CatLib.FusionCategory.Unitarity.ModuleCriterion
public import CatLib.FusionCategory.Braid.NeutralCenter
public import CatLib.FusionCategory.Codegree.Finiteness
public import CatLib.FusionCategory.Codegree.PrimeNorm
public import CatLib.FusionCategory.Codegree.SafePrime
public import CatLib.FusionCategory.Braid.SmallDimension
public import CatLib.FusionCategory.Braid.Two
public import CatLib.FusionCategory.Braid.WeaklyGroupTheoretical
public import CatLib.FusionCategory.Equivariant.Dimension
public import CatLib.FusionCategory.FibonacciAction
public import CatLib.FusionCategory.GeneratorInterchange.Extension
public import CatLib.FusionCategory.Fibonacci.Normalize
public import CatLib.FusionCategory.Fibonacci.Digon
public import CatLib.FusionCategory.Fibonacci.Square
public import CatLib.FusionCategory.TwoSummandAlgebra

-- Dimensions, indicators and sphericalization
public import CatLib.FusionCategory.Indicators
public import CatLib.FusionCategory.Sphericalization
public import CatLib.FusionCategory.Dimension.FrobeniusPerron
public import CatLib.FusionCategory.Dimension.PseudoUnitary
public import CatLib.FusionCategory.Dimension.CharacterEquality
public import CatLib.FusionCategory.Dimension.TotalPositivity
public import CatLib.FusionCategory.Symmetric.ParityGrading
public import CatLib.FusionCategory.Dimension.GaloisConjugate
public import CatLib.FusionCategory.Dimension.GraphIndex
public import CatLib.FusionCategory.Dimension.Casimir

-- Centers, modular data and centralizers
public import CatLib.FusionCategory.Center.RestrictionGram
public import CatLib.FusionCategory.Center.RestrictionSpectrum
public import CatLib.FusionCategory.Center.PositiveTransport
public import CatLib.FusionCategory.Center.MoritaOverlap
public import CatLib.FusionCategory.Center.MixedOverlap
public import CatLib.FusionCategory.Center.MixedCharacter
public import CatLib.FusionCategory.Center.TransferBlocks
public import CatLib.FusionCategory.Center.RestrictionEigen
public import CatLib.FusionCategory.Center.RestrictionExtension
public import CatLib.FusionCategory.Connection.Coordinates
public import CatLib.FusionCategory.Connection.RightAction
public import CatLib.FusionCategory.Connection.Split
public import CatLib.FusionCategory.Connection.Transport
public import CatLib.FusionCategory.Connection.Restriction
public import CatLib.FusionCategory.Finiteness.InnerGram
public import CatLib.FusionCategory.ModuleCoinduction.Joint
public import CatLib.FusionCategory.Morita.BimoduleGram
public import CatLib.FusionCategory.Dimension.MixedNormalized
public import CatLib.FusionCategory.Dimension.EvaluationGram
public import CatLib.FusionCategory.Dimension.PairedEnds
public import CatLib.FusionCategory.Morita.RegularOrbit
public import CatLib.FusionCategory.Morita.RegularRestriction
public import CatLib.FusionCategory.Dimension.RegularModule
public import CatLib.FusionCategory.Finiteness.MoritaPreimage
public import CatLib.FusionCategory.Center.InductionMonodromyTrace
public import CatLib.FusionCategory.Center.DoubleIndicatorKernel
public import CatLib.FusionCategory.Center.ModularLevel
public import CatLib.FusionCategory.Center.CyclotomicDiagonals
public import CatLib.FusionCategory.Center.WindingOneTwistSymmetry
public import CatLib.FusionCategory.Center.CongruenceTheorem
public import CatLib.FusionCategory.Center.ProjectiveCongruence
public import CatLib.FusionCategory.Center.PrimePowerCongruence
public import CatLib.FusionCategory.Center.Induction
public import CatLib.FusionCategory.Center.FPDimension
public import CatLib.FusionCategory.Center.DeligneFactorization
public import CatLib.FusionCategory.Deligne.Goursat
public import CatLib.FusionCategory.Deligne.ExtensionDuality
public import CatLib.FusionCategory.Center.MugerNondegenerate
public import CatLib.FusionCategory.Dimension.Subcategory
public import CatLib.FusionCategory.MugerLattice

-- Grothendieck rings and fusion spaces
public import CatLib.FusionCategory.FusionCategoryIntegrality
public import CatLib.FusionCategory.FusionTensorPowers
public import CatLib.FusionCategory.Grothendieck.MultifusionRing
public import CatLib.FusionCategory.Grothendieck.NearGroup
public import CatLib.FusionCategory.Grothendieck.TableRealization
public import CatLib.FusionCategory.FusionChannels.BraidedRecognition
public import CatLib.FusionCategory.FusionChannels.Gauge
public import CatLib.FusionCategory.FusionMultiplicity.BraidingSymbols
public import CatLib.FusionCategory.ClosedSimpleRibbon
public import CatLib.FusionCategory.Center.LocalDescent
public import CatLib.FusionCategory.Characters.Semisimplicity
public import CatLib.FusionCategory.Integrals.ModularLaws
public import CatLib.FusionCategory.Integrals.ProjectiveCenter
public import CatLib.FusionCategory.Center.NegativeGaussSum
public import CatLib.FusionCategory.Dimension.NondegenerateCategorical
public import CatLib.FusionCategory.Dimension.UnitaryRibbon
public import CatLib.FusionCategory.Composition.Factors
public import CatLib.FusionCategory.Core.Condensation
public import CatLib.FusionCategory.Core.Core
public import CatLib.FusionCategory.Core.SmallDimensions
public import CatLib.FusionCategory.PrimeDegrees.SmallDimensions
public import CatLib.FusionCategory.Witt.WeakGeneration
public import CatLib.FusionCategory.Fermionic.Duality
public import CatLib.FusionCategory.Fermionic.Fiber
public import CatLib.FusionCategory.Fermionic.BaseChange
public import CatLib.FusionCategory.Signature.Cyclotomic
public import CatLib.FusionCategory.Signature.WittCharge
public import CatLib.FusionCategory.Signature.Separation
public import CatLib.FusionCategory.Grading.NilpotentTower
public import CatLib.FusionCategory.Grading.TwoPrimeNonintegral
public import CatLib.FusionCategory.IndecomposablePresentation
public import CatLib.FusionCategory.Indicators.Exponent
public import CatLib.FusionCategory.Indicators.GroupedSpectrum
public import CatLib.FusionCategory.Indicators.OddMultiplicity
public import CatLib.FusionCategory.Indicators.ModularFormula
public import CatLib.FusionCategory.Indicators.WindingArithmetic
public import CatLib.FusionCategory.LocalModuleModularity
public import CatLib.FusionCategory.ModularHeight
public import CatLib.FusionCategory.MugerGaussSums
public import CatLib.FusionCategory.Symmetric.NaturalDimension
public import CatLib.FusionCategory.Unitarity.Equivalences
public import CatLib.FusionCategory.Unitarity.ModuleEquivalences
public import CatLib.Modular.Transitive.Classification
public import CatLib.FusionCategory.Pointed.EtaleExtremes
public import CatLib.FusionCategory.Pointed.EtaleTower
public import CatLib.FusionCategory.SuperWitt.FibonacciImage
public import CatLib.FusionCategory.Pointed.CondensationStages
public import CatLib.FusionCategory.Witt.IsingProducts
public import CatLib.FusionCategory.Witt.PropertySField
public import CatLib.FusionCategory.Witt.FieldRules
public import CatLib.FusionCategory.SuperWitt.FieldComparison
public import CatLib.FusionCategory.Witt.PrimitiveRelations
public import CatLib.FusionCategory.Center.IndicatorColumn
public import CatLib.FusionCategory.Indicators.PerronWeight
public import CatLib.FusionCategory.FusionMultiplicity.GaugeFunctor
public import CatLib.FusionCategory.FusionMultiplicity.LineComparison
public import CatLib.FusionCategory.FusionMultiplicity.LineScalar
public import CatLib.FusionCategory.FusionMultiplicity.RelabelVertices
public import CatLib.FusionCategory.EtaleDecomposition
public import CatLib.FusionCategory.EtaleSubcategory
public import CatLib.FusionCategory.AnisotropicQuotient
public import CatLib.FusionCategory.DominantCondensation
public import CatLib.FusionCategory.Pointed.EtaleCore

/-! # Fusion categories, indicators and intrinsic dimensions -/
