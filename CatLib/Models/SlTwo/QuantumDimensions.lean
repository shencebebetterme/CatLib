/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:50:43 +08:00
-/
module

public import CatLib.HopfAlgebra.Coalgebra
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.GroupTheory.OrderOfElement

/-! # Rank-one formulas at a root of unity (BK §3.3) -/

@[expose] public section
namespace CatLib

/-- For `q ≠ q⁻¹`, the quantum integer `[n]` vanishes exactly when the order of
`q²` divides `n`. Applied to `n+1` this gives the vanishing criterion for the
quantum dimension of the rank-one Weyl module of highest weight `n`. -/
theorem quantumInteger_eq_zero_iff {k : Type*} [Field k] (q : kˣ)
    (hq : (q : k) ≠ (q : k)⁻¹) (n : ℕ) :
    quantumInteger k q n = 0 ↔ orderOf ((q : k) ^ 2) ∣ n := by
  have hn : (q : k) ^ n ≠ 0 := pow_ne_zero _ q.ne_zero
  rw [quantumInteger, div_eq_zero_iff, or_iff_left (sub_ne_zero.mpr hq), sub_eq_zero,
    zpow_neg, zpow_natCast, orderOf_dvd_iff_pow_eq_one, pow_right_comm, pow_two]
  rw [← one_div, eq_div_iff hn]

/-- The normalized rank-one S-entry (3.3.22). At positive level parameter `κ ≥ 2`
the allowed highest weights are `0 ≤ a,b ≤ κ−2`. -/
noncomputable def slTwoS (κ a b : ℕ) : ℝ :=
  Real.sqrt (2 / (κ : ℝ)) * Real.sin (Real.pi * ((a : ℝ) + 1) * ((b : ℝ) + 1) / (κ : ℝ))

/-- Interchanging the two simple labels `a,b` leaves the rank-one entry fixed. -/
theorem slTwoS_symm (κ a b : ℕ) : slTwoS κ a b = slTwoS κ b a := by
  unfold slTwoS
  rw [mul_right_comm Real.pi]

end CatLib
