/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import CatLib.NumberTheory.CodegreeNorm
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-! # Divisibility of a formal codegree by integrality -/

namespace ModularData

/-- If `c * f = D` for a positive integer `c`, a natural number `D` and a complex algebraic
integer `f`, then `c` divides `D`: a rational algebraic integer is an integer. -/
theorem dvd_of_natCast_mul_eq_natCast {c D : ℕ} {f : ℂ} (hc : 0 < c) (hf : IsIntegral ℤ f)
    (h : (c : ℂ) * f = D) : c ∣ D := by
  apply Int.natCast_dvd_natCast.mp
  apply CatLib.dvd_of_integral_div (by exact_mod_cast hc.ne')
  push_cast
  rwa [← h, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hc.ne')]

end ModularData
