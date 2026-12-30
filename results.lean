/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 16:58:32 +08:00
-/
module

-- Category foundations
public import results.FiniteAbelianCategories
public import results.TensorCategories
public import results.DeligneTensorProduct
public import results.PivotalAndRibbon
public import results.UnitaryCategories

-- Fusion rules and dimensions
public import results.FusionRings
public import results.GrothendieckRingsAndDimensions
public import results.FusionSubcategoriesAndGradings
public import results.DimensionAndSolvability
public import results.SpectralMethods
public import results.ArithmeticOfDimensions

-- Centers and modularity
public import results.CenterInduction
public import results.ModularCategories
public import results.ModularData
public import results.IndicatorsAndCongruence
public import results.Sphericalization
public import results.PivotalHeight

-- Algebras and modules
public import results.AlgebraObjectsAndModules
public import results.AnyonCondensation
public import results.CondensationChains
public import results.CategoricalMoritaTheory

-- Symmetry and Witt theory
public import results.CategoricalSymmetry
public import results.ADEModuleGraphs
public import results.FusionExtensions
public import results.Witt
public import results.SuperWitt

-- Rigidity, finiteness and categorification obstructions
public import results.RigidityAndFiniteness
public import results.DavydovYetter
public import results.OcneanuFiniteness
public import results.ModularRankFiniteness
public import results.CategorificationObstructions
public import results.FrobeniusDivisibility

-- Models and classification
public import results.FusionSpaces
public import results.ConcreteFusionCategories
public import results.TambaraYamagami
public import results.SlTwo
public import results.WZW
public import results.PointedAndGroupTheoretical
public import results.LowRankFusionRings

-- Representations and surfaces
public import results.BraidGroups
public import results.Subfactors
public import results.TemperleyLieb
public import results.HopfAndQuantumGroups
public import results.HopfCohomology
public import results.UnitaryStrictification
public import results.Reconstruction
public import results.LieAndRepresentationTheory
public import results.ConformalBlocksAndModularFunctors
public import results.TopologicalFieldTheory

-- Higher categories and four-dimensional topology
public import results.FusionTwoCategories
public import results.FusionTwoStructure
public import results.HigherMoritaTheory
public import results.HigherCenters
public import results.HigherCondensation
public import results.PointedFusionTwoCategories
public import results.FourDimensionalStateSums

/-! # Selected CatLib definitions and theorems

Browse the [subject guide](results/README.md) or start with `results.TensorCategories`
for the assumptions of `CatLib.FusionCategory`.
Each reader groups original declarations by subject. A `#check` displays the full
statement with its hypotheses. Use Go to Definition on the name to reach the source.

For example, follow `results.FusionSpaces` from fusion rules to the matrices of
associators and braidings, then open `results.ConcreteFusionCategories` for examples.
-/
