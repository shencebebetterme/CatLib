/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 21:45:54 +08:00
-/
module

public import CatLib.Classification.RankFour.QuarticCorrectionTest

/-! # Quartic correction checks through trace 19 -/

@[expose] public section
namespace CatLib.RankFour.QuarticBounds.Outside
open scoped CatLib.RankFour.QuarticBounds.Outside

check_quartic_trace initialTrace upto1 0
check_quartic_trace upto1 upto2 1
check_quartic_trace upto2 upto3 2
check_quartic_trace upto3 upto4 3
check_quartic_trace upto4 upto5 4
check_quartic_trace upto5 upto6 5
check_quartic_trace upto6 upto7 6
check_quartic_trace upto7 upto8 7
check_quartic_trace upto8 upto9 8
check_quartic_trace upto9 upto10 9
check_quartic_trace upto10 upto11 10
check_quartic_trace upto11 upto12 11
check_quartic_trace upto12 upto13 12
check_quartic_trace upto13 upto14 13
check_quartic_trace upto14 upto15 14
check_quartic_trace upto15 upto16 15
check_quartic_trace upto16 upto17 16
check_quartic_trace upto17 upto18 17
check_quartic_trace upto18 upto19 18
check_quartic_trace upto19 upto20 19

theorem checkedThrough20 : CheckedThrough 20 := upto20

end CatLib.RankFour.QuarticBounds.Outside
