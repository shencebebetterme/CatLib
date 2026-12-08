module

public import CatLib.Classification.RankFour.QuarticCorrection.Through35

/-! # Quartic correction checks through trace 36 -/

@[expose] public section
namespace CatLib.RankFour.QuarticBounds.Outside
open scoped CatLib.RankFour.QuarticBounds.Outside

check_quartic_trace checkedThrough35 upto36 35
check_quartic_trace upto36 upto37 36

theorem checkedThrough37 : CheckedThrough 37 := upto37

end CatLib.RankFour.QuarticBounds.Outside
