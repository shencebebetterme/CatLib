/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:19:45 +08:00
-/
module

public import CatLib.Classification.RankFour.Census.CheckZero
public import CatLib.Classification.RankFour.Census.CheckOne
public import CatLib.Classification.RankFour.Census.CheckHigher

/-! # Kernel certificate for the short rank-four search -/

@[expose] public section
namespace CatLib.RankFour.Census

theorem complete_true : complete = true := by
  apply List.all_eq_true.mpr
  intro b hb
  have k := List.mem_range.mp hb
  rcases b with _ | _ | b
  · exact slice_zero
  · exact slice_one
  · exact slice_high _ (by omega) k

end CatLib.RankFour.Census
