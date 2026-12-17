/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 21:45:54 +08:00
-/
module

public import CatLib.Classification.RankFour.QuarticCorrection.Through20

/-! # Quartic correction checks through trace 27 -/

@[expose] public section
namespace CatLib.RankFour.QuarticBounds.Outside
open scoped CatLib.RankFour.QuarticBounds.Outside

check_quartic_trace checkedThrough20 upto21 20
check_quartic_trace upto21 upto22 21
check_quartic_trace upto22 upto23 22
check_quartic_trace upto23 upto24 23
check_quartic_trace upto24 upto25 24
check_quartic_trace upto25 upto26 25
check_quartic_trace upto26 upto27 26
check_quartic_trace upto27 upto28 27

theorem checkedThrough28 : CheckedThrough 28 := upto28

end CatLib.RankFour.QuarticBounds.Outside
