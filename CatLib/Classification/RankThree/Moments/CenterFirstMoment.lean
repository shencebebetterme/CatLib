/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.FusionCategory.Indicators.IndicatorSpherical
public import CatLib.FusionCategory.Center.DimensionSquare
public import CatLib.Classification.RankTwo.Center.CenterMaschke
public import CatLib.Classification.RankTwo.Center.CenterClassification
public import CatLib.Classification.RankThree.Moments.Moments

public import CatLib.FusionCategory.Center.GaussSums

/-! # The central moments used in rank three -/

@[expose] public section
namespace CatLib.RankThree
export CatLib.FusionCenter (inductionTwistTrace center_gaussSum_pow inductionTwistTrace_unit
  center_gaussSum center_moment_zero_one)
end CatLib.RankThree
