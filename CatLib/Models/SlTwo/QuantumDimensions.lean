/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:50:43 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.QuantumOrder
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! # Rank-one formulas at a root of unity (BK §3.3) -/

@[expose] public section
namespace CatLib

/-- The normalized rank-one S-entry (3.3.22). At positive level parameter `κ ≥ 2`
the allowed highest weights are `0 ≤ a,b ≤ κ−2`. -/
noncomputable def slTwoS (κ a b : ℕ) : ℝ :=
  Real.sqrt (2 / (κ : ℝ)) * Real.sin (Real.pi * ((a : ℝ) + 1) * ((b : ℝ) + 1) / (κ : ℝ))

/-- Interchanging the two simple labels `a,b` leaves the rank-one entry fixed. -/
theorem slTwoS_symm (κ a b : ℕ) : slTwoS κ a b = slTwoS κ b a := by
  unfold slTwoS
  rw [mul_right_comm Real.pi]

end CatLib
