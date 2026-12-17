/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 23:46:45 +08:00
-/
module

public import CatLib.NumberTheory.ShortFejerBounds

/-! # Eleven-moment atom bound used by the near-group case -/

@[expose] public section
namespace CatLib.RankFour
export CatLib.TwistMoments (nearGroup_eleven_atom_bound nearGroup_coefficient_le_six_of_moments)
end CatLib.RankFour
