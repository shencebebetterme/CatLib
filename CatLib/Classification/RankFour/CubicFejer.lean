/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 21:24:37 +08:00
-/
module

public import CatLib.NumberTheory.ShortFejerBounds

/-! # The six-moment Fejér bound for the cubic branch -/

@[expose] public section
namespace CatLib.RankFour
export CatLib.TwistMoments (cubic_circle_atom_bound cubic_twist_atom_bound)
end CatLib.RankFour
