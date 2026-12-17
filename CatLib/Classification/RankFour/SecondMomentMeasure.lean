/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 20:17:48 +08:00
-/
module

public import CatLib.FusionCategory.Indicators.SquaredTwistMeasure
public import CatLib.Classification.RankThree.Moments.CenterFirstMoment

/-! # The squared-twist measure in the rank-four bounds -/

@[expose] public section
namespace CatLib.RankFour
export CatLib.FusionCenter (center_squared_twist_moment square_sector_bound)
end CatLib.RankFour
