/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 22:11:56 +08:00
-/
module

public import CatLib.Classification.RankFour.QuarticCorrection.Through37

/-! # Quartic correction checks through trace 38 -/

@[expose] public section
namespace CatLib.RankFour.QuarticBounds.Outside
open scoped CatLib.RankFour.QuarticBounds.Outside

check_quartic_trace checkedThrough37 upto38 37
check_quartic_trace upto38 upto39 38

theorem checkedThrough39 : CheckedThrough 39 := upto39

end CatLib.RankFour.QuarticBounds.Outside
