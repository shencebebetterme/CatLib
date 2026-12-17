/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 21:04:35 +08:00
-/
module

public import CatLib.Models.SlTwo.RacahVolume
public import CatLib.Models.SlTwo.RacahSeriesSupport
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Square roots in the fundamental pentagon

The shared factor is `√(dₓ B/(d꜀ dₑ dₜ)) / [k+1]!`, where `B` is the
modified factorial product `Frame.mass`. The two neighbors contribute
`U` and `V`, and the opposite side contributes `M dₜ`. Nonzero series
support supplies precisely the lower bounds for the factorial steps.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.Racah.Frame

variable (w : Frame) (k : ℕ)

/-- Normalizing factor of a single Racah series with dimensions `dx,dy`. -/
def normal (dx dy : ℝ) : ℝ :=
  Real.sqrt (dx * dy * w.vol k) / qFactorial k (k+1)

/-- Common normalization of the three terms of the recurrence. -/
def common (dx dc de dt : ℝ) : ℝ :=
  Real.sqrt (dx * w.mass k / (dc * de * dt)) / qFactorial k (k+1)

private theorem sqrt_factor {a b c d : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (he : a * b = c^2 * d) : Real.sqrt a * Real.sqrt b = c * Real.sqrt d := by
  rw [← Real.sqrt_mul ha, he, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

variable {w k} {dx dy dc de dt : ℝ}

/-- The middle weight `y` cancels against the two fundamental denominators. -/
theorem normal_neighbor {s : Frame} {u p : ℝ}
    (hx : 0 < dx) (hy : 0 < dy) (hc : 0 < dc) (he : 0 < de) (ht : 0 < dt)
    (hu : 0 ≤ u) (hvol : s.vol k * p = w.mass k * u) :
    s.normal k dx dy * Real.sqrt (u * p / (dy * dc * de * dt)) =
      w.common k dx dc de dt * u := by
  unfold normal common
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm _ u]
  congr 1
  apply sqrt_factor (mul_nonneg (mul_pos hx hy).le (vol_nonneg _ _)) hu
  field_simp
  linear_combination u * hvol

theorem normal_center
    (hx : 0 < dx) (hc : 0 < dc) (he : 0 < de) (ht : 0 < dt)
    (hm : 1 ≤ w.u-w.s ∧ w.u-w.s ≤ k+1) (hn : w.sum k ≠ 0) :
    w.normal k dx dt * Real.sqrt (w.M k * w.T k / (dc * de)) =
      w.common k dx dc de dt * (w.M k * dt) := by
  obtain ⟨_, hv⟩ := sum_support hn
  have hvol := w.vol_mul_T k hm.1 (by omega)
  have hM : 0 < w.M k := bracket_pos_of_range hm
  unfold normal common
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm _ (w.M k * dt)]
  congr 1
  apply sqrt_factor (mul_nonneg (mul_pos hx ht).le (vol_nonneg _ _)) (mul_pos hM ht).le
  field_simp
  linear_combination hvol

theorem normal_down
    (hx : 0 < dx) (hy : 0 < dy) (hc : 0 < dc) (he : 0 < de) (ht : 0 < dt)
    (hl : 1 ≤ w.l-w.r+1 ∧ w.l-w.r+1 ≤ k+1)
    (hm : 1 ≤ w.m-w.r+1 ∧ w.m-w.r+1 ≤ k+1)
    (hn : w.down.sum k ≠ 0) :
    w.down.normal k dx dy * Real.sqrt (w.U k * w.P k / (dy * dc * de * dt)) =
      w.common k dx dc de dt * w.U k := by
  obtain ⟨_, hv⟩ := sum_support hn
  dsimp only [down] at hv
  exact normal_neighbor hx hy hc he ht
    (mul_pos (bracket_pos_of_range hl) (bracket_pos_of_range hm)).le
    (w.down_vol_mul_P k hl.1 hm.1 (by omega) (by omega))

theorem normal_up
    (hx : 0 < dx) (hy : 0 < dy) (hc : 0 < dc) (he : 0 < de) (ht : 0 < dt)
    (hi : 1 ≤ w.v-w.i+1 ∧ w.v-w.i+1 ≤ k+1)
    (hj : 1 ≤ w.v-w.j+1 ∧ w.v-w.j+1 ≤ k+1)
    (hn : w.up.sum k ≠ 0) :
    w.up.normal k dx dy * Real.sqrt (w.V k * w.Q k / (dy * dc * de * dt)) =
      w.common k dx dc de dt * w.V k := by
  obtain ⟨_, hv⟩ := sum_support hn
  dsimp only [up] at hv
  exact normal_neighbor hx hy hc he ht
    (mul_pos (bracket_pos_of_range hi) (bracket_pos_of_range hj)).le
    (w.up_vol_mul_Q k hi.1 hj.1 (by omega) (by omega))

end CatLib.SlTwo.Racah.Frame
