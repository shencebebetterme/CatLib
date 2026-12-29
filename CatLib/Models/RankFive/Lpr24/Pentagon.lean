/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:36:03 +08:00
-/
module

public import CatLib.Models.RankFive.Lpr24.Symbols

/-! # The pentagon for all admissible LPR24 paths -/

@[expose] public section
namespace CatLib.RankFive.Lpr24
open FusionMultiplicity

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

theorem pentagon : symbols.Pentagon := by
  unfold IntegerSymbols.Pentagon
  intro a
  fin_cases a <;> decide +kernel

end CatLib.RankFive.Lpr24
