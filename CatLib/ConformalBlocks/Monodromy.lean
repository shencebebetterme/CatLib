/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:50:43 +08:00
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! # Monodromy in logarithmic coordinates -/

@[expose] public section

namespace CatLib.ConformalBlocks

/-- Nested affine sewing charts `z ↦ a + t*z` compose by multiplying scales.
Here `b` and `s` give the centre and scale of the inner chart (Example 6.2.7). -/
theorem sewingChart_assoc {K : Type*} [CommRing K] (a t b s z : K) :
    a + t * (b + s * z) = (a + t * b) + (t * s) * z := by ring

/-- Pulling the resonant system in Example 6.3.3 back along `z = exp w` gives
`y₂′ = exp w + y₂` when `y₁ = 1`. The solution vanishing at zero is `w exp w`. -/
theorem resonantLogSolution_deriv (w : ℂ) :
    HasDerivAt (fun u : ℂ ↦ u * Complex.exp u) (Complex.exp w + w * Complex.exp w) w := by
  simpa [Pi.mul_def] using (hasDerivAt_id w).mul (Complex.hasDerivAt_exp w)

/-- On the cover `z = exp w` of the punctured plane, `(1, w exp w)` solves
Example 6.3.3. One circuit adds `2πi z` to its second component. -/
theorem resonantLogSolution_turn (w : ℂ) :
    (w + 2 * Real.pi * Complex.I) * Complex.exp (w + 2 * Real.pi * Complex.I) =
      w * Complex.exp w + (2 * Real.pi * Complex.I) * Complex.exp w := by
  rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, add_mul]

/-- At `z = 1` continuation sends the second component from zero to `2πi`.
Thus the solution from Example 6.3.3 has nontrivial monodromy. -/
theorem resonantLogSolution_changes :
    (2 * Real.pi * Complex.I) * Complex.exp (2 * Real.pi * Complex.I) ≠ 0 := by
  rw [Complex.exp_two_pi_mul_I, mul_one]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero

/-- If `κ` is not rational, exponents `r/κ` and `s/κ` with rational numerators
cannot differ by a nonzero integer `n`. This is the nonresonance step in Theorem 6.5.3. -/
theorem rationalResidues_nonresonant {κ : ℂ} (hκ : ∀ q : ℚ, κ ≠ (q : ℂ))
    (r s : ℚ) (n : ℤ) (hn : n ≠ 0) : (r : ℂ) / κ - (s : ℂ) / κ ≠ n := by
  intro h
  have hκ₀ : κ ≠ 0 := by simpa using hκ 0
  have hn₀ : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  apply hκ ((r - s) / n)
  push_cast
  apply (eq_div_iff hn₀).2
  have h' := (div_eq_iff hκ₀).1 (by simpa [sub_div] using h : ((r : ℂ) - s) / κ = n)
  rw [mul_comm, ← h']

/-- The multiplier corresponding to the additive charge `a` in Theorem 6.7.12. -/
noncomputable def chargeMultiplier (a : ℂ) : ℂ := Complex.exp (Real.pi * Complex.I * a)

/-- The relation `K = exp(πia)` determines the additive charge modulo two.
For `a` and `b` the same multiplier occurs exactly when they differ by an even integer. -/
theorem chargeMultiplier_eq_iff (a b : ℂ) :
    chargeMultiplier a = chargeMultiplier b ↔ ∃ n : ℤ, a - b = 2 * (n : ℂ) := by
  rw [chargeMultiplier, chargeMultiplier, Complex.exp_eq_exp_iff_exp_sub_eq_one,
    Complex.exp_eq_one_iff, ← mul_sub]
  have hπi : (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, mul_left_cancel₀ hπi (hn.trans (by ring))⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, by rw [hn]; ring⟩

end CatLib.ConformalBlocks
