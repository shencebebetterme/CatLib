/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 21:45:54 +08:00
-/
module

public import CatLib.Classification.RankFour.QuarticCorrection.Through28

/-! # Quartic correction checks through trace 32 -/

@[expose] public section
namespace CatLib.RankFour.QuarticBounds.Outside
open scoped CatLib.RankFour.QuarticBounds.Outside

check_quartic_trace checkedThrough28 upto29 28
check_quartic_trace upto29 upto30 29
check_quartic_trace upto30 upto31 30
check_quartic_trace upto31 upto32 31
check_quartic_trace upto32 upto33 32

theorem checkedThrough33 : CheckedThrough 33 := upto33

end CatLib.RankFour.QuarticBounds.Outside
