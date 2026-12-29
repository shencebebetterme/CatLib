/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:36:02 +08:00
-/
module

public import CatLib.Models.RankFive.Lpr24.Symbols

/-! # The inverse recoupling matrices for LPR24 -/

@[expose] public section
namespace CatLib.RankFive.Lpr24
open FusionMultiplicity

set_option maxRecDepth 100000
set_option maxHeartbeats 7000000

theorem rows : symbols.Rows := by
  unfold IntegerSymbols.Rows
  decide +kernel

theorem columns : symbols.Columns := by
  unfold IntegerSymbols.Columns
  decide +kernel

end CatLib.RankFive.Lpr24
