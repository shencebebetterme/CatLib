/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-09 00:10:56 +08:00
-/
module

public import CatLib.TensorCategory.Bimodule.TorusInvariant
public import CatLib.Modular.LinearLift

-- Ribbon structure, categorical traces and nondegeneracy
public import CatLib.Modular.HopfLink
public import CatLib.Modular.LatticeCharacter
public import CatLib.Modular.AffineCharacters
public import CatLib.Modular.WeylDimensionProduct
public import CatLib.Modular.MugerCriterion
public import CatLib.Modular.PremodularTwistBound
public import CatLib.Modular.RibbonLevelField
public import CatLib.Modular.CyclotomicRibbon
public import CatLib.Modular.VafaCentralChargeBound
public import CatLib.Modular.ColumnCharge
public import CatLib.Modular.LinearGalois
public import CatLib.Modular.PrimeDimension.Modular
public import CatLib.Modular.PrimeDimension.Five
public import CatLib.Modular.TableNorm
public import CatLib.Modular.FusionTraceInteger
public import CatLib.Modular.SelfCrossing

-- Modular data and choices of normalization
public import CatLib.Modular.DatumArithmetic
public import CatLib.Modular.DatumOfRibbon
public import CatLib.Modular.DataEquiv
public import CatLib.Modular.MignardSchauenburg
public import CatLib.Modular.GaussSumTorsion
public import CatLib.Modular.OrientedHopfLink
public import CatLib.Modular.ComplexHopfLink
public import CatLib.Modular.EncirclingProjector
public import CatLib.Modular.HopfLinkEquiv
public import CatLib.Modular.OrientedVerlinde
public import CatLib.Modular.NormalizedRibbon
public import CatLib.Modular.NormalizedChoices
public import CatLib.Modular.NormalizedFusionChoices
public import CatLib.Modular.NormalizedRibbonComparison
public import CatLib.Modular.NormalizedVerlinde

-- Verlinde formulas and Galois actions
public import CatLib.Modular.SphericalClassEquation
public import CatLib.Modular.SignedFourierBounds
public import CatLib.Modular.Verlinde
public import CatLib.Modular.CategoricalVerlinde
public import CatLib.Modular.Centralizer
public import CatLib.Modular.RibbonMatrixUnitary
public import CatLib.FusionCategory.Center.CongruenceIntersection
public import CatLib.FusionCategory.Center.ProjectiveGalois
public import CatLib.Modular.GaloisParity
public import CatLib.Modular.HigherGaussGalois
public import CatLib.ModularFunctor.HandleBlocks
public import CatLib.ModularFunctor.TorusSurgery
public import CatLib.Modular.AlternatingFourier
public import CatLib.Modular.LevelFourier
public import CatLib.Modular.VerlindePresentation
public import CatLib.Modular.WZW
public import CatLib.Modular.JointObstruction
public import CatLib.Modular.PointedMatrices
public import CatLib.Modular.MugerMoments
public import CatLib.Modular.GaloisSecond
public import CatLib.Modular.Balancing
public import CatLib.Modular.ActionCoprime
public import CatLib.Modular.ActionEquations
public import CatLib.Modular.DatumIdeal
public import CatLib.Modular.DatumLifts
public import CatLib.Modular.JointIdeal
public import CatLib.Modular.LiftCoordinates

/-! # Modular data, categorical S-matrices and the Verlinde formula -/
