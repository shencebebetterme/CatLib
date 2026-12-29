/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:01:00 +08:00
-/
module

public import CatLib.Classification.RankFive.QuadraticData

/-! # Conductor reduction for quadratic signed spectra

The combined Fourier bound cuts off large even conductors. The
separate ordinary and signed bounds are stronger at odd conductors.
See S. Palcoux, *Grothendieck rings of rank 5*, §6.2.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive
open RankFour.QuadraticConductor
set_option maxHeartbeats 660000
set_option backward.isDefEq.respectTransparency false

namespace QuadraticData
variable {c : ℕ} (d : QuadraticData c)
include d

theorem no_large (large : 24 ≤ c) : False := by
  have cp : (24:ℝ) ≤ c := by exact_mod_cast large
  have weight := (unit_weights d.trace d.coeff d.pell d.short).2.2.2.2 large
  have t : 12 * d.E.mass^2 ≤ 2 * positiveGap d.E d.A ^ 2 := by
    linarith only [d.gap_square,mul_le_mul_of_nonneg_right cp (sq_nonneg d.E.mass)]
  have h := d.cutoff (by norm_num) (by norm_num) (by norm_num)
    d.total_two_thirds t (d.h_weight weight)
  have u := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 4 by norm_num)
    (show (0:ℝ) < 24 by norm_num) cp
  linarith only [h,u]

theorem odd_bounds (odd : c % 2 = 1) :
    positiveGap d.E d.A ^ 2 ≤ 1/(c:ℝ) ∧ d.E.gap^2 + d.H.gap^2 ≤ 1/(c:ℝ) := by
  have g : c.gcd 4 = 1 := ((Nat.coprime_two_right.mpr (Nat.odd_iff.mpr odd)).pow_right 2).gcd_eq_one
  simpa only [g,Nat.cast_one] using And.intro d.ordinary d.signed

theorem no_odd (large : 13 ≤ c) (odd : c % 2 = 1) : False := by
  have cp : (13:ℝ) ≤ c := by exact_mod_cast large
  obtain ⟨a,b⟩ := d.odd_bounds odd
  have u : 1/(c:ℝ) ≤ 1/13 := one_div_le_one_div_of_le (by norm_num) cp
  have t : d.E.mass ≤ 2/13 := by
    nlinarith only [d.gap_square,a,u,mul_le_mul_of_nonneg_right cp (sq_nonneg d.E.mass)]
  have lo : 5 ≤ d.U := by
    have h : c * 1^2 ≤ c * d.V^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left d.coeff 2)
    nlinarith only [h,d.pell,large]
  have wt := d.h_weight_of_trace lo (w := 3/7) (by norm_num)
  have s : 2/3-2/13 ≤ d.H.mass := by linarith only [t,d.total_two_thirds]
  nlinarith only [wt,s,b,u,sq_nonneg d.E.gap]

theorem no_twelve (hc : c = 12) : False := by
  subst c
  have g := d.four_le (Or.inr (Or.inr rfl))
  have mass := d.total_le (by decide) g
  norm_num at mass
  have t : 6 * d.E.mass^2 ≤ 2 * positiveGap d.E d.A ^ 2 := by
    have h := d.gap_square
    norm_num at h
    linarith only [h]
  have wt := (unit_weights d.trace d.coeff d.pell d.short).2.2.2.1 rfl
  have q := d.cutoff (by norm_num) (by norm_num) (by norm_num) mass t (d.h_weight wt)
  norm_num at q

theorem discriminant_cases : c = 5 ∨ c = 8 := by
  rcases d.disc with h|h|h|⟨h,g⟩|h
  · exact .inl h
  · exact .inr h
  · exact (d.no_twelve h).elim
  · exact (d.no_odd h g).elim
  · exact (d.no_large h).elim

theorem g_of_eight (hc : c = 8) : d.g = 4 := by
  subst c
  have lo := d.four_le (Or.inr (Or.inl rfl))
  have ne := d.not_five rfl
  by_contra bad
  have mass := d.total_le (by decide : 0 < 6) (by omega)
  norm_num at mass
  have t : 4 * d.E.mass^2 ≤ 2 * positiveGap d.E d.A ^ 2 := by
    have h := d.gap_square
    norm_num at h
    linarith only [h]
  have wt := (unit_weights d.trace d.coeff d.pell d.short).2.2.1 rfl
  have q := d.cutoff (by norm_num) (by norm_num) (by norm_num) mass t (d.h_weight wt)
  norm_num at q

end QuadraticData
end CatLib.RankFive
