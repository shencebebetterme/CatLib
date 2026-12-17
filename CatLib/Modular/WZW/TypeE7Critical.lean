/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 21:38:57 +08:00
-/
module

public import CatLib.Modular.WZW.TypeE7Phase

/-! # A non-cyclotomic factor in the critical E₇ rows

Dividing the factor by its central monomial makes it purely imaginary.
For shifted levels from 21 through 48 the two sine terms have sum
strictly greater than one, while the remaining product has absolute
value at most one.
-/

@[expose] public section
noncomputable section
namespace CatLib.WZW.TypeE7.Critical
open DynkinType
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

def core (q w : ℂ) : ℂ :=
  q^24*w^4 - q^22*w^2 - q^20*w^4 - q^20*w^2 + q^16*w^4 -
    q^8 + q^4*w^2 + q^4 + q^2*w^2 - 1

private theorem center (q w : ℂ) (hq : q ≠ 0) (hw : w ≠ 0) :
    core q w = q^12*w^2 *
      ((q^4 + (q^4)⁻¹ - 1) * ((q^8*w^2) - (q^8*w^2)⁻¹) -
        (q^10 - (q^10)⁻¹) - (q^8 - (q^8)⁻¹)) := by
  unfold core
  field_simp
  ring

def angle (k : ℕ) : ℝ := Real.pi / (E₇.shiftedLevel k : ℝ)

private theorem phase (k n : ℕ) :
    v k ^ n = Complex.exp (↑((n : ℝ) * angle k) * Complex.I) := by
  rw [v, ← Complex.exp_nat_mul, angle]
  congr 1
  push_cast
  rw [← div_div]
  ring

theorem cos_phase (k n : ℕ) :
    v k ^ n + (v k ^ n)⁻¹ = (↑(2 * Real.cos (n * angle k)) : ℂ) := by
  rw [phase, ← Complex.exp_neg, ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I,
    Complex.cos_neg, Complex.sin_neg]
  push_cast
  ring

private theorem sin_phase (k n : ℕ) :
    v k ^ n - (v k ^ n)⁻¹ = ↑(Real.sin (n * angle k)) * (2 * Complex.I) := by
  rw [phase, ← Complex.exp_neg, ← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I,
    Complex.cos_neg, Complex.sin_neg]
  push_cast
  ring

private theorem trig_bound (t x : ℝ) (ht : Real.pi / 48 ≤ t) (ht' : t ≤ Real.pi / 21) :
    (2 * Real.cos (4*t) - 1) * Real.sin x - Real.sin (10*t) - Real.sin (8*t) < 0 := by
  have hp := Real.pi_pos
  have hc := Real.cos_nonneg_of_mem_Icc (x := 4*t) ⟨by linarith,by linarith⟩
  have h₁ : |2 * Real.cos (4*t) - 1| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [Real.cos_le_one (4*t)]
  have h₂ := mul_le_mul h₁ (Real.abs_sin_le_one x) (abs_nonneg _) zero_le_one
  rw [← abs_mul, abs_le] at h₂
  have h₃ := Real.sin_lt_sin_of_lt_of_le_pi_div_two (x := Real.pi / 6) (y := 10*t)
    (by linarith) (by linarith) (by linarith)
  have h₄ := Real.sin_le_sin_of_le_of_le_pi_div_two (x := Real.pi / 6) (y := 8*t)
    (by linarith) (by linarith) (by linarith)
  rw [Real.sin_pi_div_six] at h₃ h₄
  linarith [h₂.2]

theorem core_ne {k : ℕ} (hk : 3 ≤ k) (hk' : k ≤ 30) (r : ℕ) :
    core (v k) (v k ^ r) ≠ 0 := by
  have hq := v_ne_zero k
  rw [center _ _ hq (pow_ne_zero _ hq), ← pow_mul, ← pow_add _ 8,
    cos_phase, sin_phase, sin_phase, sin_phase]
  apply mul_ne_zero (by positivity)
  have h₁ : Real.pi / 48 ≤ angle k := by
    unfold angle
    apply div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
    rw [shiftedLevel, show E₇.dualCoxeter = 18 from by decide]
    exact_mod_cast (show k+18 ≤ 48 by omega)
  have h₂ : angle k ≤ Real.pi / 21 := by
    unfold angle
    apply div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num)
    rw [shiftedLevel, show E₇.dualCoxeter = 18 from by decide]
    exact_mod_cast (show 21 ≤ k+18 by omega)
  have e := (trig_bound _ (↑(8+r*2 : ℕ) * angle k) h₁ h₂).ne
  have h := mul_ne_zero (Complex.ofReal_ne_zero.mpr e)
    (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) Complex.I_ne_zero)
  push_cast at h ⊢
  convert h using 1
  ring

end CatLib.WZW.TypeE7.Critical
