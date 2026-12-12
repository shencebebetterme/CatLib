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
public import results.SpectralMethods
public import results.ArithmeticOfDimensions

-- Centers and modularity
public import results.CenterInduction
public import results.ModularCategories
public import results.ModularData
public import results.IndicatorsAndCongruence
public import results.Sphericalization

-- Algebras and modules
public import results.AlgebraObjectsAndModules
public import results.AnyonCondensation
public import results.CategoricalMoritaTheory

-- Symmetry and Witt theory
public import results.CategoricalSymmetry
public import results.FusionExtensions
public import results.Witt
public import results.SuperWitt

-- Rigidity, finiteness and categorification obstructions
public import results.RigidityAndFiniteness
public import results.DavydovYetter
public import results.OcneanuFiniteness
public import results.ModularRankFiniteness
public import results.CategorificationObstructions

-- Models and classification
public import results.FusionSpaces
public import results.ConcreteFusionCategories
public import results.TambaraYamagami
public import results.SlTwo
public import results.PointedAndGroupTheoretical
public import results.LowRankFusionRings

-- Representations and surfaces
public import results.HopfAndQuantumGroups
public import results.LieAndRepresentationTheory
public import results.ConformalBlocksAndModularFunctors
public import results.RibbonDiagrams
public import results.SurfaceStates
public import results.FiniteGaugeTheory

/-! # Selected CatLib definitions and theorems

Start with `results.TensorCategories` for the assumptions of `CatLib.FusionCategory`.
Each reader groups original declarations by subject. A `#check` displays the full
statement with its hypotheses. Use Go to Definition on the name to reach the source.

For example, follow `results.FusionSpaces` from fusion rules to the matrices of
associators and braidings, then open `results.ConcreteFusionCategories` for examples.
-/
