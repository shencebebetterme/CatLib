/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:24:03 +08:00
-/
module

public import papers.P20261119_Dong_Palcoux_Plessis_GrothendieckRingsRank4.Impl.Data
public import CatLib.Classification.RankFour.Census.PolynomialProperties

@[expose] public section
namespace Papers.Rank4
export CatLib.RankFour.Census (Coefficients coefficients coefficients_polynomial)
end Papers.Rank4

namespace Papers.Rank4
export CatLib (minor2 minor3 det4 det4_eq_det)
namespace Coefficients
export CatLib.RankFour.Census.Coefficients
  (polynomial evalInt monic natDegree coeff_zero polynomial_injective realQuartic)
end Coefficients
end Papers.Rank4
