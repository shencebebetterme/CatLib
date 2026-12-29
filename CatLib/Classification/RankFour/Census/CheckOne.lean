/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:18:40 +08:00
-/
module

public import CatLib.Classification.RankFour.Census.SmallRows

/-! # The first Casimir diagonal with smaller mixed square coefficient one

The kernel checks each pair of mixed square coefficients separately to limit memory use.
-/

@[expose] public section
namespace CatLib.RankFour.Census
set_option maxHeartbeats 80000000
set_option maxRecDepth 70000

theorem slice_one : slice 1 = true := by
  apply List.all_eq_true.mpr
  intro c hc
  have t : c < 12 := List.mem_range.mp hc
  clear hc
  interval_cases c <;> as_aux_lemma => decide +kernel

end CatLib.RankFour.Census
