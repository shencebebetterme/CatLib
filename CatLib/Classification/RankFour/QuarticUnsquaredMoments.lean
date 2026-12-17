/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 22:18:32 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.Classification.RankFour.QuarticIndicatorMoments
public import CatLib.FusionCategory.Sphericalization.SignIndicators

public import CatLib.FusionCategory.Sphericalization.TwistPowerMoments

/-! # Signed twist moments used by the rank-four classification -/

@[expose] public section
namespace CatLib.RankFour
export CatLib.SelfDualSphericalization (liftIndicatorDifference liftIndicatorDifference_mem liftIndicatorDifference_unit unsquared_center_moment unsquared_moment_of_fixed_indicators)
end CatLib.RankFour
