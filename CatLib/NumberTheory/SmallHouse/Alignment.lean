/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 05:01:57 +08:00
-/
module

public import CatLib.NumberTheory.SmallHouse.Harmonics

/-! # Controlling a cubic correlation by the omitted translate -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean.Harmonic
open Finset Filter Topology Polynomial
open scoped Classical
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

open scoped ComplexConjugate
variable {a b : ℂ}

private theorem distance (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ‖a-b‖^2 = 2 - 2*(a*conj b).re := by
  have e {x : ℂ} (h : ‖x‖ = 1) : x.re*x.re+x.im*x.im = 1 := by
    rw [← Complex.normSq_apply,Complex.normSq_eq_norm_sq,h,one_pow]
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.conj_re,Complex.conj_im]
  linarith [e ha,e hb]

private theorem positive_alignment (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (large : 37/10 ≤ 2*a.re + 2*b.re) : -1 ≤ 2*(a^3*conj b).re := by
  have e : ‖a^2+a+1‖ ≤ 3 := by
    refine (norm_add_le _ _).trans ?_
    have q := norm_add_le (a^2) a
    rw [norm_pow,ha,one_pow] at q
    rw [norm_one]
    linarith
  have t : ‖a^3-b‖ ≤ 3*‖a-1‖ + ‖b-1‖ := by
    rw [show a^3-b = (a^2+a+1)*(a-1) + -(b-1) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg,norm_mul]
    exact add_le_add_left (mul_le_mul_of_nonneg_right e (norm_nonneg _)) _
  have l : ‖a^3-b‖^2 ≤ 10 * (‖a-1‖^2 + ‖b-1‖^2) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) t 2).trans ?_
    nlinarith [sq_nonneg (‖a-1‖ - 3*‖b-1‖)]
  rw [distance (by simp [ha] : ‖a^3‖ = 1) hb,distance ha (norm_one),distance hb (norm_one),
    map_one,mul_one,mul_one] at l
  linarith

theorem alignment (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (large : 37/10 ≤ |2*a.re + 2*b.re|) : -1 ≤ 2*(a^3*conj b).re := by
  rcases le_abs.mp large with pos|neg
  · exact positive_alignment ha hb pos
  have h := positive_alignment (a := -a) (b := -b) (by simp [ha]) (by simp [hb])
    (by simp only [Complex.neg_re]; linarith)
  simpa [show (-a)^3 = -(a^3) by ring] using h

theorem sq_coords (ha : ‖a‖ = 1) : a.re^2+a.im^2 = 1 := by
  rw [sq,sq,← Complex.normSq_apply,Complex.normSq_eq_norm_sq,ha,one_pow]

theorem corr_bound (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) {t : ℝ}
    (cases' : t = 2 ∨ t = 1 ∧ (37/10 ≤ |2*a.re + 2*b.re| ∨
      (2*a.re)^2 = 3 ∧ (2*b.re)^2 = 3)) :
    -t ≤ 2*(a^3*conj b).re := by
  rcases cases' with rfl|⟨rfl,h⟩
  · have b := (abs_le.mp (Complex.abs_re_le_norm (a^3*conj b))).1
    simp only [norm_mul,norm_pow,RCLike.norm_conj,ha,hb,one_pow,one_mul] at b
    linarith
  rcases h with h|⟨x,y⟩
  · exact alignment ha hb h
  have r : (a^3).re = 0 := by
    rw [show a^3 = a*a*a by ring]
    simp only [Complex.mul_re,Complex.mul_im]
    linear_combination a.re * x - 3*a.re * sq_coords ha
  have u : (a^3).im^2 = 1 := by
    have e := sq_coords (show ‖a^3‖ = 1 by simp [ha])
    rw [r] at e
    linarith
  have v : b.im^2 = 1/4 := by linarith [sq_coords hb]
  rw [Complex.mul_re,r,Complex.conj_im]
  nlinarith [sq_nonneg ((a^3).im+2*b.im)]

end CatLib.CyclotomicMean.Harmonic
