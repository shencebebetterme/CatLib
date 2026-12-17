/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 17:49:55 +08:00
-/
module

public import CatLib.ConformalBlocks.Monodromy

/-! # Scalar residues on the logarithmic cover and additive central charges -/

@[expose] public section
namespace CatLib.ConformalBlocks

/-- For the connection `d + r dz/z`, write `z = exp w`. The horizontal solution
with value one at the origin of the cover has derivative `-r` times itself. -/
theorem logHorizontal_deriv (r w : ℂ) :
    HasDerivAt (fun u : ℂ => Complex.exp (-r * u)) (-r * Complex.exp (-r * w)) w := by
  simpa [mul_comm] using ((hasDerivAt_id' w).const_mul (-r)).cexp

/-- A positive turn acts on a scalar residue by `exp(-2πi r)` (BK 6.3.2 and 7.8.9).
This calculation also applies to each individual eigenspace of a diagonal system. -/
theorem logHorizontal_turn (r w : ℂ) :
    Complex.exp (-r * (w + 2 * Real.pi * Complex.I)) =
      Complex.exp (-r * (2 * Real.pi * Complex.I)) * Complex.exp (-r * w) := by
  rw [mul_add, Complex.exp_add, mul_comm]

/-- Representatives chosen once per class modulo ℤ cannot differ by a nonzero
integer. Here `rep` is the lift of such a choice to ℂ (BK 6.3.9). -/
theorem residueSection_nonresonant (rep : ℂ → ℂ)
    (period : ∀ x (n : ℤ), rep (x + n) = rep x)
    (fix : ∀ x, rep (rep x) = rep x) (a b : ℂ) (n : ℤ) (hn : n ≠ 0) :
    rep a - rep b ≠ (n : ℂ) := by
  intro h
  have he : rep a = rep b + n := (sub_eq_iff_eq_add'.mp h)
  have : rep a = rep b := by
    calc
      rep a = rep (rep a) := (fix a).symm
      _ = rep (rep b + n) := congrArg rep he
      _ = rep b := (period (rep b) n).trans (fix b)
  rw [this, sub_self] at h
  exact hn (by exact_mod_cast h.symm)

/-- Removing the integral grading in a homogeneous insertion cancels the
integer part of its logarithmic residue (BK 7.4.13). -/
theorem graded_log_deriv (Δ w : ℂ) (d : ℤ) :
    HasDerivAt (fun u : ℂ => Complex.exp ((d : ℂ) * u) * Complex.exp ((Δ - d) * u))
      (Δ * Complex.exp (Δ * w)) w := by
  simp_rw [← Complex.exp_add, ← add_mul, add_sub_cancel]
  simpa [mul_comm] using ((hasDerivAt_id' w).const_mul Δ).cexp

/-- Every nonzero multiplicative charge admits an additive charge. Together
with `chargeMultiplier_eq_iff` this describes all choices (BK 6.7.12–13). -/
theorem exists_chargeMultiplier_iff (K : ℂ) : (∃ a, chargeMultiplier a = K) ↔ K ≠ 0 := by
  constructor
  · rintro ⟨a, rfl⟩
    exact Complex.exp_ne_zero _
  · intro h
    have hp : (Real.pi : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) Complex.I_ne_zero
    exact ⟨Complex.log K / (Real.pi * Complex.I), by
      rw [chargeMultiplier, mul_div_cancel₀ _ hp, Complex.exp_log h]⟩

/-- Dualizing inverts the multiplier, in particular for charges ±c/2. -/
theorem chargeMultiplier_neg (a : ℂ) :
    chargeMultiplier (-a) = (chargeMultiplier a)⁻¹ := by
  rw [chargeMultiplier, chargeMultiplier, mul_neg, Complex.exp_neg]

end CatLib.ConformalBlocks
