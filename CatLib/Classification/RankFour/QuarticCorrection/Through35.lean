/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 22:11:56 +08:00
-/
module

public import CatLib.Classification.RankFour.QuarticCorrection.Through33

/-! # Quartic correction checks through trace 34 -/

@[expose] public section
namespace CatLib.RankFour.QuarticBounds.Outside
open scoped CatLib.RankFour.QuarticBounds.Outside

check_quartic_trace checkedThrough33 upto34 33
check_quartic_trace upto34 upto35 34

theorem checkedThrough35 : CheckedThrough 35 := upto35

end CatLib.RankFour.QuarticBounds.Outside
