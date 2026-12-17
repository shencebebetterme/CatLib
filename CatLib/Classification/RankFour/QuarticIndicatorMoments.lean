/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 20:25:30 +08:00
-/
module

public import CatLib.TensorCategory.Basic

public import CatLib.FusionCategory.Sphericalization.DimensionField
public import CatLib.FusionCategory.Sphericalization.SignedCharacters
public import CatLib.Classification.RankThree.Moments.SignMoments
public import CatLib.Classification.RankThree.Cubic.IndicatorValues
public import CatLib.LinearAlgebra.CharacterAverages
public import CatLib.NumberTheory.DimensionEmbeddings
public import CatLib.NumberTheory.SmallCyclotomic

public import CatLib.FusionCategory.Sphericalization.SquaredTwistMoments

/-! # Signed twist moments used by the rank-four classification -/

@[expose] public section
namespace CatLib.RankFour
export CatLib.SelfDualSphericalization (columns_of_separating full_degree_columns full_degree_squared_twist_moments four_squared_twist_moments)
end CatLib.RankFour
