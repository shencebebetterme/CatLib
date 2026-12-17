/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:55:53 +08:00
-/
module

public import CatLib.Models.EvenSU2Five.Symbols

/-! # Pentagon and orthogonality for the even SU(2)₅ associator -/

@[expose] public section
noncomputable section
namespace CatLib.EvenSU2Five
open CatLib
set_option maxRecDepth 16384
set_option maxHeartbeats 0

/-- All four-spin matrix coefficients of the pentagon. -/
theorem entries_pentagon : ∀ a b c d e x p z t, pentagonEntry a b c d e x p z t := by
  intro a b
  fin_cases a <;> fin_cases b <;> decide +kernel

end CatLib.EvenSU2Five
