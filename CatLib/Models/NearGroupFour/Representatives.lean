/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 04:47:05 +08:00
-/
module

public import CatLib.Models.NearGroupFour.Pentagon
public import CatLib.Models.NearGroupFour.Coefficients

/-! # Checking the representative pentagons in integral coordinates

One set consists of the fifteen blocks containing the unit. The other
consists of the normalized source paths on four X inputs, with all
admissible target paths retained.
-/

@[expose] public section
namespace CatLib.NearGroupFour.Translation

open Coeff FusionMultiplicity.IntegerSymbols

set_option maxRecDepth 100000
set_option maxHeartbeats 35000000

variable (s : Shape)

theorem mixed : withUnit s (arithmetic s) := by
  suffices h : @withUnit s R _ sparseAdd (arithmetic s) by
    rw [sparseAdd_eq] at h
    exact h
  cases s <;> unfold withUnit PentagonAt <;> as_aux_lemma => decide +kernel

theorem representatives : reduced s (arithmetic s) := by
  suffices h : @reduced s R _ sparseAdd (arithmetic s) by
    rw [sparseAdd_eq] at h
    exact h
  cases s <;> unfold reduced <;> as_aux_lemma => decide +kernel

end CatLib.NearGroupFour.Translation
