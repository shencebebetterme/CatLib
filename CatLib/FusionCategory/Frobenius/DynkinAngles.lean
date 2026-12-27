/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:35:35 +08:00
-/
module

public import CatLib.FusionCategory.Frobenius.Dynkin

/-! # Perron weights at the centers of the ADE diagrams

A chain of length n contributes sin(nθ)/sin((n+1)θ) to the central
eigenvalue equation. We check that equation for θ = π/h in each type.
-/

@[expose] public section
noncomputable section
namespace CatLib.RootedGraph.Dynkin
open Frobenius.SmallGraph Real
set_option maxHeartbeats 1000000

def value (h : ℕ) : ℝ := 2 * cos (π / h)
def ratio (h n : ℕ) : ℝ := wave h (n+1) / wave h (n+2)

theorem rec (h n : ℕ) :
    wave h (n+2) = value h * wave h (n+1) - wave h n := wave_rec h n

theorem two (h : ℕ) : wave h 2 = value h * wave h 1 := by
  simpa [show wave h 0 = 0 by simp [wave]] using rec h 0

theorem reflect {h j k : ℕ} (pos : 0 < h) (sum : j+k = h) : wave h j = wave h k := by
  unfold wave
  have ne : (h:ℝ) ≠ 0 := by positivity
  have eq : (j:ℝ) + k = h := by exact_mod_cast sum
  rw [show (j:ℝ) * (π / h) = π - k * (π / h) by
    rw [eq_sub_iff_add_eq,← add_mul,eq,mul_div_cancel₀ _ ne],sin_pi_sub]

theorem endpoint (n : ℕ) : ratio (n+3) n = value (n+3) := by
  unfold ratio
  rw [reflect (j:=n+1) (k:=2) (by omega) (by omega),
    reflect (j:=n+2) (k:=1) (by omega) (by omega),two,
    mul_div_cancel_right₀ _ (wave_pos (by omega) (by omega)).ne']

theorem path (n m : ℕ) :
    ratio (n+m+4) n + ratio (n+m+4) m = value (n+m+4) := by
  let h := n+m+4
  unfold ratio
  rw [reflect (j:=m+1) (k:=n+3) (by omega) (by omega),
    reflect (j:=m+2) (k:=n+2) (by omega) (by omega),← add_div,
    show n+3 = n+1+2 by omega, rec _ (n+1),add_sub_cancel,
    mul_div_cancel_right₀ _ (wave_pos (by omega) (by omega)).ne']

theorem fork (n : ℕ) :
    let h := 2*(n+3)
    ratio h 0 + ratio h 0 + ratio h n = value h := by
  intro h
  have mid : wave h (n+3) = 1 := by
    unfold wave
    rw [show (↑(n+3) : ℝ) * (π / h) = π / 2 by
      dsimp [h]; push_cast; field_simp, sin_pi_div_two]
  have t : value h = 2 * wave h (n+2) := by
    have e := rec h (n+2)
    rw [show n+2+1 = n+3 by omega,mid,mul_one,
      reflect (j:=n+2+2) (k:=n+2) (by omega) (by omega)] at e
    linarith
  have a := rec h (n+1)
  rw [show n+1+2 = n+3 by omega,mid] at a
  have w := wave_pos (show 0 < 1 by omega) (show 1 < h by omega)
  have u := wave_pos (show 0 < n+2 by omega) (show n+2 < h by omega)
  simp only [ratio, Nat.zero_add, two, t]
  field_simp
  rw [t] at a
  linarith

private theorem cos5 (x : ℝ) :
    2 * cos (5*x) = (2*cos x)^5 - 5 * (2*cos x)^3 + 5 * (2*cos x) := by
  have h := cos_add (3*x) (2*x)
  have a := cos_sub (3*x) (2*x)
  rw [show 3*x-2*x=x by ring] at a
  rw [show 3*x+2*x=5*x by ring] at h
  rw [cos_three_mul, cos_two_mul] at h a
  linear_combination 2*h+2*a

theorem e6 : value 12 ^ 4 - 4 * value 12 ^ 2 + 1 = 0 := by
  let t := value 12
  have eq : t^3 - 3*t = √2 := by
    have h := cos_three_mul (π/12)
    rw [show 3*(π/12) = π/4 by ring,cos_pi_div_four] at h
    norm_num [t,value]
    linear_combination -2*h
  have lt : t^2 ≠ 2 := by
    have h := cos_lt_cos_of_nonneg_of_le_pi (show 0 ≤ π/12 by positivity)
      (show π/4 ≤ π by linarith [pi_pos]) (by linarith [pi_pos])
    rw [cos_pi_div_four] at h
    norm_num [t,value]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]
  apply (mul_eq_zero.mp (show (t^2-2)*(t^4-4*t^2+1)=0 by
    linear_combination (t^3-3*t+√2)*eq + Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2))).resolve_left
  exact sub_ne_zero.mpr lt

theorem e7 : value 18 ^ 6 - 6 * value 18 ^ 4 + 9 * value 18 ^ 2 - 3 = 0 := by
  let t := value 18
  have eq : t^3 - 3*t = √3 := by
    have h := cos_three_mul (π/18)
    rw [show 3*(π/18) = π/6 by ring,cos_pi_div_six] at h
    norm_num [t,value]
    linear_combination -2*h
  linear_combination (t^3-3*t+√3)*eq + Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)

theorem e8 : value 30 ^ 8 - 7 * value 30 ^ 6 + 14 * value 30 ^ 4 - 8 * value 30 ^ 2 + 1 = 0 := by
  let t := value 30
  have eq : t^5 - 5*t^3 + 5*t = √3 := by
    have h := cos5 (π/30)
    rw [show 5*(π/30) = π/6 by ring,cos_pi_div_six] at h
    norm_num [t,value]
    linarith
  have lt : t^2 ≠ 3 := by
    have h := cos_lt_cos_of_nonneg_of_le_pi (show 0 ≤ π/30 by positivity)
      (show π/6 ≤ π by linarith [pi_pos]) (by linarith [pi_pos])
    rw [cos_pi_div_six] at h
    norm_num [t,value]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3),Real.sqrt_nonneg 3]
  apply (mul_eq_zero.mp (show (t^2-3)*(t^8-7*t^6+14*t^4-8*t^2+1)=0 by
    linear_combination (t^5-5*t^3+5*t+√3)*eq + Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3))).resolve_left
  exact sub_ne_zero.mpr lt

theorem exceptional (n : ℕ) (lo : 1 ≤ n) (hi : n ≤ 3) :
    let h := if n=1 then 12 else if n=2 then 18 else 30
    ratio h 0 + ratio h 1 + ratio h n = value h := by
  intro h
  have hn : 5 < h := by dsimp [h]; split_ifs <;> omega
  have w₂ : 0 < wave h 2 := wave_pos (by omega) (by omega)
  have w₃ : 0 < wave h 3 := wave_pos (by omega) (by omega)
  have w₄ : 0 < wave h 4 := wave_pos (by omega) (by omega)
  have w₅ : 0 < wave h 5 := wave_pos (by omega) (by omega)
  have a : wave h 3 = value h * wave h 2 - wave h 1 := rec h 1
  have b : wave h 4 = value h * wave h 3 - wave h 2 := rec h 2
  have c : wave h 5 = value h * wave h 4 - wave h 3 := rec h 3
  rcases (show n = 1 ∨ n = 2 ∨ n = 3 by omega) with rfl|rfl|rfl <;> norm_num [ratio] <;> field_simp <;> simp only [c,b,a,two]
  · rw [show value h = value 12 by rfl]
    linear_combination -(wave h 1)^2 * e6
  · rw [show value h = value 18 by rfl]
    linear_combination -value 18 * (wave h 1)^3 * e7
  · rw [show value h = value 30 by rfl]
    linear_combination -(wave h 1)^3 * e8

end CatLib.RootedGraph.Dynkin
