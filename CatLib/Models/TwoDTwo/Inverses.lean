/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 03:39:32 +08:00
-/
module

public import CatLib.Models.TwoDTwo.Symbols
public import CatLib.FusionCategory.FusionMultiplicity.IntegerSymbols

/-! # Orthogonality of the 2D2 recoupling matrices

In the chosen real gauge the inverse is the transpose. The table for
the reverse map takes its arguments in the same order as the forward
one, making the two tables definitionally equal.
-/

@[expose] public section
namespace CatLib.TwoDTwo
open Coeff FusionMultiplicity

def symbols : IntegerSymbols 4 R := ⟨multiplicity, scale, times, numerator, numerator⟩

theorem evaluation : symbols.Evaluation value (2 : ℂ) :=
  ⟨value_zero, value_add, value_times, value_scale, by norm_num⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem rows : symbols.Rows := by
  unfold IntegerSymbols.Rows
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
theorem columns : symbols.Columns := by
  unfold IntegerSymbols.Columns
  decide +kernel

end CatLib.TwoDTwo
