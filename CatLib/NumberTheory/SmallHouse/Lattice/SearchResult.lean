/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 05:58:16 +08:00
-/
module

public import CatLib.NumberTheory.SmallHouse.Lattice.Codes

/-! # Checking the two bounded lattice searches -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean.Lattice
open Finset Filter Topology Polynomial
open scoped Classical
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 2000000

private theorem checked0 : scan (testCode false) (rows false) 0 (scale false * 92) = true := by
  apply split_scan
  intro i
  apply split_again
  intro j
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem checked1 : scan (testCode true) (rows true) 0 (scale true * 92) = true := by
  apply split_scan
  intro i
  apply split_again
  intro j
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem checked (s : Bool) (a : Index → ℤ) (lt : qform (gram s) a < 92) :
    testCode s (code a) = true := by
  apply certify (scale_pos s) (rows_length s) (rows_valid s) (rows_exact s) _ a lt
  cases s
  · exact checked0
  exact checked1

end CatLib.CyclotomicMean.Lattice
