/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 05:03:32 +08:00
-/
module

public import CatLib.NumberTheory.SmallHouse.MixedMoments

/-! # Excluding two conjugate pairs at primes at least seventeen -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean.Harmonic
open Finset Filter Topology Polynomial
open scoped Classical
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

variable {p : ℕ} {u v a b : ℂ}

theorem omitted (y : ℕ → ℝ) (hp : 0 < p)
    (h : ∀ k < p, k ≠ 0 → |y k| ≤ 76/33)
    {t : ℝ} (cap : |y 0| ≤ t) (large : 531/100 ≤ t^2) :
    ∑ k ∈ range p, y k ^4 ≤ 531/100 * (∑ k ∈ range p, y k ^2) + t^2*(t^2-531/100) := by
  have z : 0 ∈ range p := mem_range.mpr hp
  have l := sum_le_sum (s := (range p).erase 0) (f := fun k => y k^4)
    (g := fun k => (531/100)*y k^2) fun k hk => by
      obtain ⟨ne,hk⟩ := mem_erase.mp hk
      have le := pow_le_pow_left₀ (abs_nonneg _) (h k (mem_range.mp hk) ne) 2
      rw [sq_abs] at le
      nlinarith [mul_nonneg (sq_nonneg (y k)) (by linarith : 0 ≤ 531/100 - y k ^ 2)]
  have e := pow_le_pow_left₀ (abs_nonneg _) cap 2
  rw [sq_abs] at e
  have q := mul_nonneg (sub_nonneg.mpr e) (by linarith [sq_nonneg (y 0)] : 0 ≤ t^2 + y 0^2 - 531/100)
  rw [← mul_sum] at l
  rw [← add_sum_erase _ _ z,← add_sum_erase _ (fun k => y k ^2) z]
  linarith

namespace Modes
variable (h : Modes p u v)
include h

theorem second (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ∑ k ∈ range p, (tone u a k + tone v b k)^2 = 4*p := by
  have big := h.large
  simp only [add_sq,sum_add_distrib,mul_assoc (2:ℝ),← mul_sum,h.orthogonal,
    tone_second h.left (by omega) ha,tone_second h.right (by omega) hb]
  ring

theorem fourth (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ∑ k ∈ range p, (tone u a k + tone v b k)^4 = 36*p +
      4 * ((∑ k ∈ range p, tone u a k ^3 * tone v b k) +
      ∑ k ∈ range p, tone v b k ^3 * tone u a k) := by
  have big := h.large
  have poly (s t : ℝ) : (s+t)^4 = s^4+t^4+6*(s^2*t^2)+4*(s^3*t+t^3*s) := by ring
  simp only [poly,sum_add_distrib,← mul_sum,h.mix22 ha hb,
    tone_fourth h.left (by omega) ha,tone_fourth h.right (by omega) hb]
  ring

theorem fourth_lb (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) {t : ℝ}
    (case' : t = 2 ∨ t = 1 ∧ (37/10 ≤ |2*a.re + 2*b.re| ∨
      (2*a.re)^2 = 3 ∧ (2*b.re)^2 = 3)) :
    (36 - 4*t)*p ≤ ∑ k ∈ range p, (tone u a k + tone v b k)^4 := by
  rw [h.fourth ha hb]
  by_cases c : Cross u v
  · rw [h.flip.zero_corr hb a (h.exclusive c)]
    linarith [h.corr ha hb case']
  rw [h.zero_corr ha b c]
  have r := h.flip.corr hb ha (t := t) (by rwa [add_comm (2*b.re),@and_comm ((2*b.re)^2 = 3) ((2*a.re)^2 = 3)])
  linarith

theorem four_impossible (pl : 17 ≤ p) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (bound : ∀ k < p, k ≠ 0 → |tone u a k + tone v b k| ≤ 76/33) : False := by
  have big : (17:ℝ) ≤ p := by exact_mod_cast pl
  have upper (t : ℝ) := omitted (t := t) (fun k => tone u a k + tone v b k) h.prime.pos bound
  have z : tone u a 0 + tone v b 0 = 2*a.re + 2*b.re := by simp [tone]
  rw [h.second ha hb,z] at upper
  rcases le_total |2*a.re+2*b.re| (37/10) with l|l
  · linarith [upper _ l (by norm_num),h.fourth_lb ha hb (.inl rfl)]
  have cap : |2*a.re+2*b.re| ≤ 4 := by
    have r := abs_le.mp ((Complex.abs_re_le_norm a).trans_eq ha)
    have s := abs_le.mp ((Complex.abs_re_le_norm b).trans_eq hb)
    rw [abs_le]
    constructor <;> linarith
  linarith [upper _ cap (by norm_num),h.fourth_lb ha hb (.inr ⟨rfl,.inl l⟩)]

end Modes

end CatLib.CyclotomicMean.Harmonic
