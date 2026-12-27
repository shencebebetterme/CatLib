/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 22:23:21 +08:00
-/
module

public import CatLib.FusionCategory.AlgebraModules
public import CatLib.RingTheory.Frobenius.Dualizable

/-! # Algebra objects and module categories -/

open CategoryTheory CatLib

/-! ## Algebras and actions -/

-- An internal algebra has a unit and associative multiplication.
#check MonObj
#check Mon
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

/-! ## Right modules without a braiding

For `A : Mon C`, the left action on `RightModules A.X` is `X ⊙ₗ M`
with carrier `X ⊗ M.A`. No commutativity of `A` is required.
-/

-- The free module on X has carrier X ⊗ A. Evaluation at the unit represents maps out of A_A.
#check RightModules.freeAdjunction
#check RightModules.leftModuleAction
#check RightModules.regularHomLinearEquiv
-- Right exactness of tensorRight A suffices for finiteness. In fusion C it is automatic.
#check RightModules.finiteAbelian_of_preservesFiniteColimits
#check RightModules.finiteAbelian
-- Separability gives semisimplicity and exactness over any field.
#check RightModules.semisimple_of_fusion
#check RightModules.exactAction_of_separable
-- Over an algebraically closed field of characteristic zero the converse holds.
#check RightModules.separable_iff_semisimple
-- For separable A with dimₖ Hom(𝟙,A) = 1, A_A generates a single component.
#check RightModules.indecomposable_of_separable_of_finrank_one

/-! ## Relative tensor products -/

-- Arrows from the relative tensor product classify balanced maps.
#check relativeTensor.homEquiv
-- Bimodules over an algebra form a monoidal category under relative tensor product.
#check bimoduleMonoidalCategory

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
-- The carrier dimension d M = fusionFPDim k M.A satisfies this law for arbitrary A.
#check RightModules.carrier_isModuleFPDimension
-- In an indecomposable finite semisimple module category the standard normalization fixes it uniquely.
#check existsUnique_moduleFPDimension

/-! ## Symmetric Frobenius algebras over commutative rings -/

-- The trace pairing and its unique inverse tensor detect full dualizability.
#check Frobenius.exists_dual_sums
#check Frobenius.IsSymmetricFrobeniusTriple.dualizable
#check Frobenius.IsFullyDualizable.exists_copairing
#check Frobenius.separable_symmetric_iff_fullyDualizable_trace
