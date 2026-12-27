/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:48:38 +08:00
-/
module

public import CatLib.FusionCategory.SuperWitt.Stabilization
public import CatLib.FusionCategory.Fermionic.FieldKernel
public import CatLib.FusionCategory.SuperWitt.DeligneSuperization

public import CatLib.FusionCategory.SuperWitt.LiftTransport

public import CatLib.FusionCategory.Fermionic.IsingGenerator
public import CatLib.FusionCategory.ModularExtension.Sixteen.KitaevIndices

public import CatLib.FusionCategory.Witt.ChargeInvariant
public import CatLib.FusionCategory.Witt.ChargeObstruction
public import CatLib.FusionCategory.Witt.ChargeRank
public import CatLib.FusionCategory.Witt.SurfaceModels
public import CatLib.FusionCategory.ModularExtension.Minimal.UnitaryWitt
public import CatLib.FusionCategory.ModularExtension.Minimal.AdditiveInvariant
public import CatLib.FusionCategory.ModularExtension.Sixteen.Charge
public import CatLib.FusionCategory.Witt.DimensionField
public import CatLib.FusionCategory.Witt.Extension
public import CatLib.FusionCategory.Witt.FermionAnisotropy
public import CatLib.FusionCategory.Witt.SpinCharge
public import CatLib.FusionCategory.Witt.HalfDimension
public import CatLib.FusionCategory.Fermionic.UnitaryGluing
public import CatLib.FusionCategory.Fermionic.MarkedSeparation
public import CatLib.FusionCategory.Fermionic.RelativeAction
public import CatLib.FusionCategory.ModularExtension.FiniteClasses
public import CatLib.FusionCategory.ModularExtension.Minimal.DimensionFour
public import CatLib.FusionCategory.ModularExtension.Minimal.UnitaryCount
public import CatLib.FusionCategory.ModularExtension.Minimal.Kinds
public import CatLib.FusionCategory.ModularExtension.Minimal.SVecGroup
public import CatLib.FusionCategory.SuperWitt.RelativeProduct

/-! # Witt theory of nondegenerate braided fusion categories

The group uses linear braided equivalences, Deligne products and Drinfeld centers.
Its categorical representatives admit finite reduction by connected étale condensation.
Over the complex numbers, quotienting by the Ising class gives the super-Witt group.
-/
