module

public import CatLib.TensorCategory.Module.ModuleSemisimplicity
public import CatLib.TensorCategory.Module.AlgebraMorita
public import CatLib.TensorCategory.Module.Reconstruction
public import CatLib.TensorCategory.Module.FusionInternalHom
public import CatLib.FusionCategory.Dimension.ModuleCategory

/-! # Algebra objects and module categories -/

open CategoryTheory CatLib

/-! ## Algebras and actions -/

-- An internal algebra has a unit and associative multiplication.
#check MonObj
-- Multiplication admits a bimodule section.
#check IsSeparableAlgebraObject
-- A Frobenius algebra has comultiplication intertwining the regular actions.
#check IsFrobeniusAlgebraObject
-- A connected étale algebra is commutative, separable, and contains the unit with multiplicity one.
#check IsConnectedEtaleAlgebraObject
-- Left modules, right modules, and bimodules carry their action-preserving maps.
#check CategoryTheory.Mod
#check RightModules
#check Bimod

/-! ## Tensor products and semisimplicity -/

-- Arrows from the relative tensor product classify balanced maps.
#check relativeTensor.homEquiv
-- Bimodules over an algebra form a monoidal category under relative tensor product.
#check bimoduleMonoidalCategory
-- Modules over a separable algebra in a finite semisimple base decompose into simple modules.
#check RightModules.semisimple_of_fusion

/-! ## Internal Homs and Morita theory -/

-- The internal Hom represents maps from an acting object applied to the source.
#check ModuleInternalHom
-- For the regular action, the internal Hom is the target tensored with the right dual of the source.
#check ModuleInternalHom.regular
-- In a multifusion category the internal Hom is a biproduct with explicit simple multiplicities.
#check ModuleInternalHom.fusionWitness
-- Identify any other representing object with this biproduct.
#check ModuleInternalHom.isoFusionObject
-- In the split case the multiplicities are the dimensions of the action Hom spaces.
#check ModuleInternalHom.fusionWitnessOfSplit
-- Composition on the internal Hom from an object to itself gives an algebra.
#check ModuleInternalHom.endAlgebra
-- This internal End algebra has the computed biproduct as its carrier.
#check ModuleInternalHom.fusionEnd
-- Internal Hom out of a separator reconstructs a semisimple category as a module category.
#check ModuleInternalHom.reconstructionModuleEquivalence
-- A finite semisimple module category admits an algebra presentation.
#check ModuleInternalHom.exists_moduleEquivalence
-- Two-sided inverse bimodules exist exactly when the right module categories are module equivalent.
#check algebraMoritaEquivalent_iff

/-! ## Frobenius–Perron dimension -/

-- A positive additive dimension on module objects scales by FP dimension under the action.
#check IsModuleFPDimension
-- In an indecomposable finite semisimple module category the standard normalization fixes it uniquely.
#check existsUnique_moduleFPDimension
