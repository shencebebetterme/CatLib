/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 21:45:54 +08:00
-/
module

public import CatLib.Classification.RankFour.QuarticCorrection.Through39

/-! # Quartic correction checks through trace 40 -/

@[expose] public section
namespace CatLib.RankFour.QuarticBounds.Outside
open scoped CatLib.RankFour.QuarticBounds.Outside

check_quartic_trace checkedThrough39 upto40 39
check_quartic_trace upto40 upto41 40

theorem checkedThrough41 : CheckedThrough 41 := upto41

end CatLib.RankFour.QuarticBounds.Outside
