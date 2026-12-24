/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 19:08:11 +08:00
-/
module

public import CatLib.FusionRing.Analysis.SelfDualSpectrum

/-! # Weighted row estimates for the Fourier S-matrix

Liu, Palcoux and Wu, Proposition 8.2. Interpolation of a single row
needs only its Euclidean norm and the sharp entry bound. We state the
estimates for all positive powers on either side of two before making
the conjugate-exponent substitution.
-/

@[expose] public section
noncomputable section
namespace CatLib.FourierPair.SelfDual
open scoped Classical
open Finset
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
variable {I A : Type*} [Fintype I] [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
  {P : FourierPair I A} (D : P.SelfDual)
local notation "d" => P.canonical.weight
local notation "μ" => (∑ i, P.canonical.weight i ^ 2)

private theorem weighted_power {w x : ℝ} (hw : 0 < w) (hx : 0 ≤ x) {q : ℝ} (hq : 0 < q) :
    w ^ (2-q) * x^q = x^2 * (x/w)^(q-2) := by
  rcases hx.eq_or_lt with rfl|h
  · simp [Real.zero_rpow hq.ne']
  rw [Real.div_rpow h.le hw.le,Real.rpow_sub h,Real.rpow_two,show 2-q = -(q-2) by ring,
    Real.rpow_neg hw.le]
  have := Real.rpow_pos_of_pos hw (q-2)
  field_simp

theorem S_ratio_bound (k j : I) : ‖D.S k j‖ / d j ≤ d k / P.scale := by
  rw [div_le_iff₀ (P.canonical.weight_pos j),div_mul_eq_mul_div]
  exact D.S_bound k j

theorem row_upper (k : I) {q : ℝ} (hq : 2 ≤ q) :
    ∑ j, (d j) ^ (2-q) * ‖D.S k j‖ ^ q ≤ (d k / P.scale) ^ (q-2) := by
  conv_rhs => rw [← one_mul ((d k / P.scale) ^ (q-2)),← D.S_row_sq k,Finset.sum_mul]
  apply sum_le_sum
  intro j _
  rw [weighted_power (P.canonical.weight_pos j) (norm_nonneg _) (by linarith : 0 < q)]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (div_nonneg (norm_nonneg _) (P.canonical.weight_pos j).le)
    (D.S_ratio_bound k j) (sub_nonneg.mpr hq)) (sq_nonneg _)

theorem row_lower (k : I) {q : ℝ} (hp : 0 < q) (hq : q ≤ 2) :
    (d k / P.scale) ^ (q-2) ≤ ∑ j, (d j) ^ (2-q) * ‖D.S k j‖ ^ q := by
  conv_lhs => rw [← one_mul ((d k / P.scale) ^ (q-2)),← D.S_row_sq k,Finset.sum_mul]
  apply sum_le_sum
  intro j _
  rw [weighted_power (P.canonical.weight_pos j) (norm_nonneg _) hp]
  rcases (norm_nonneg (D.S k j)).eq_or_lt with h|h
  · simp [← h]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
    (div_pos h (P.canonical.weight_pos j)) (D.S_ratio_bound k j)
    (sub_nonpos.mpr hq)) (sq_nonneg _)

include D in
theorem scaled_power (k : I) (a : ℝ) :
    (d k / P.scale) ^ a = d k ^ a * μ ^ (-a / 2) := by
  rw [← D.scale_sq,Real.div_rpow (P.canonical.weight_pos k).le P.scale_pos.le,
    ← Real.rpow_two,← Real.rpow_mul P.scale_pos.le,show (2 : ℝ)*(-a/2) = -a by ring,
    Real.rpow_neg P.scale_pos.le,div_eq_mul_inv]

/-- Proposition 8.2(1). -/
theorem S_conjugate_power (k : I) {t : ℝ} (ht : 1 < t) (h : t ≤ 2) :
    ∑ j, (d j) ^ ((t-2)/(t-1)) * ‖D.S k j‖ ^ (t/(t-1)) ≤
      d k ^ ((2-t)/(t-1)) * μ ^ ((t-2)/(2*t-2)) := by
  have ht' : 0 < t-1 := by linarith
  have e : 2 ≤ t/(t-1) := (le_div_iff₀ ht').mpr (by linarith)
  have u := D.row_upper k e
  have h₁ : 2 - t/(t-1) = (t-2)/(t-1) := by field_simp; ring
  have h₂ : t/(t-1)-2 = (2-t)/(t-1) := by field_simp; ring
  have h₃ : -((2-t)/(t-1))/2 = (t-2)/(2*t-2) := by
    rw [show 2*t-2 = 2*(t-1) by ring]
    field_simp
    ring
  rw [h₂,D.scaled_power,h₃] at u
  simpa only [h₁] using u

/-- Proposition 8.2(2). -/
theorem S_lower_power (j : I) {t : ℝ} (ht : 1 < t) (h : t ≤ 2) :
    d j ^ (t-2) * μ ^ (1-t/2) ≤ ∑ k, ‖D.S j k‖ ^ t * d k ^ (2-t) := by
  have e := D.row_lower j (zero_lt_one.trans ht) h
  rw [D.scaled_power,show -(t-2)/2 = 1-t/2 by ring] at e
  simpa only [mul_comm (d _ ^ (2-t))] using e

/-- Proposition 8.2(3). -/
theorem S_entry (j k : I) : ‖D.S j k‖ ≤ d j * d k * μ ^ (-(1/2 : ℝ)) := by
  rw [← D.scale_sq,Real.rpow_neg (sq_nonneg _),← Real.sqrt_eq_rpow,
    Real.sqrt_sq P.scale_pos.le,← div_eq_mul_inv]
  exact D.S_bound j k

end CatLib.FourierPair.SelfDual
