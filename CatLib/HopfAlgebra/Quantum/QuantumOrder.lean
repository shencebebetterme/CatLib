/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 22:36:34 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.SerreCoefficients
public import Mathlib.GroupTheory.OrderOfElement

/-! # Vanishing at roots of unity

The proofs come from Ce Shen’s rank-one dimension and WZW
divided-power formulas in CatLib.
-/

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

namespace QuantumGroup

/-- The first vanishing factorial occurs at the order of the square of the parameter. -/
theorem quantumFactorial_eq_zero_iff {k : Type*} [Field k] (q : kˣ)
    (hq : (q : k) ≠ (q : k)⁻¹) (ho : 0 < orderOf ((q : k) ^ 2)) (n : ℕ) :
    quantumFactorial q n = 0 ↔ orderOf ((q : k) ^ 2) ≤ n := by
  induction n with
  | zero => simp [not_le.mpr ho]
  | succ n ih =>
    rw [quantumFactorial_succ, mul_eq_zero, ih, quantumInteger_eq_zero_iff q hq]
    constructor
    · rintro (h|h)
      · exact h.trans (Nat.le_succ n)
      · exact Nat.le_of_dvd (Nat.succ_pos _) h
    · intro h
      rcases h.eq_or_lt with he | hl
      · exact Or.inr (dvd_of_eq he)
      · exact Or.inl (Nat.le_of_lt_succ hl)

end QuantumGroup
end CatLib
