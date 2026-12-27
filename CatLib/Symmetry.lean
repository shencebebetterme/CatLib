/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 23:48:38 +08:00
-/
module

public import CatLib.FusionCategory.Grading.DiagramExtension

public import CatLib.FusionCategory.Grading.FixedExtension
public import CatLib.FusionCategory.Grading.MarkedCrossedRealization

public import CatLib.FusionCategory.Grading.PicardCrossedRealization

public import CatLib.FusionCategory.Grading.PicardSectorPullback
public import CatLib.FusionCategory.Grading.PicardAssociatorPullback
public import CatLib.FusionCategory.Grading.PicardSectorTwist

public import CatLib.FusionCategory.Grading.PicardSectorObstruction
public import CatLib.FusionCategory.Grading.PicardCrossingTensor

public import CatLib.FusionCategory.Grading.Nilpotence
public import CatLib.TensorCategory.Equivariantization.Dimension
public import CatLib.TensorCategory.Equivariantization.StabilizerIrreducible
public import CatLib.TensorCategory.Crossed.Nondegenerate
public import CatLib.TensorCategory.Crossed.Modularity
public import CatLib.FusionCategory.Grading.RelativeModularity
public import CatLib.FusionCategory.Grading.RelativeProjectorAction
public import CatLib.TensorCategory.Crossed.Trivial
public import CatLib.TensorCategory.Crossed.TrivialGrading
public import CatLib.TensorCategory.Tannaka.Reconstruction
public import CatLib.TensorCategory.Tannaka.SuperTannakian
public import CatLib.FusionCategory.Symmetric.Deligne
public import CatLib.TensorCategory.Equivariantization.MonoidalFunctor
public import CatLib.TensorCategory.Equivariantization.RepLinear
public import CatLib.TensorCategory.Deequivariantization.RecoveryFusion
public import CatLib.TensorCategory.Deequivariantization.RepRecovery
public import CatLib.TensorCategory.Deequivariantization.CanonicalEmbedding
public import CatLib.TensorCategory.Equivariantization.RepNaturality
public import CatLib.TensorCategory.Deequivariantization.FunctorRecovery
public import CatLib.FusionCategory.Morita.BimoduleAutomorphisms
public import CatLib.FusionCategory.Morita.ProductClasses
public import CatLib.FusionCategory.Grading.ComponentCenterLift
public import CatLib.TensorCategory.Extension.Cohomology
public import CatLib.TensorCategory.Extension.Trivial
public import CatLib.FusionCategory.Center.IdentityAutCenter
public import CatLib.FusionCategory.Center.ActionObstructionLifts
public import CatLib.TensorCategory.Extension.CorrectionTorsor
public import CatLib.FusionCategory.Grading.PicardClassification
public import CatLib.FusionCategory.Grading.MarkedClasses
public import CatLib.FusionCategory.Grading.MarkingEquivalence
public import CatLib.FusionCategory.Grading.ExtensionObstructions

/-! # Group actions, gradings, reconstruction and gauging

The underlying action is coherent. For a crossed braiding the ordinary braiding on
`Cᴳ` uses the equivariance of its second argument on each homogeneous summand.
Faithful gradings are classified by their bimodule products and balanced
associators. The two obstructions and both torsors use those same data.
-/
