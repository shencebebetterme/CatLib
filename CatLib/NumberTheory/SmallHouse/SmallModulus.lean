/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 05:07:43 +08:00
-/
module

public import CatLib.NumberTheory.SmallHouse.Peak

/-! # An integral polynomial test below eight thirds -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean
open Finset Filter Topology Polynomial
open scoped Classical
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

open scoped ComplexConjugate

/-- On this interval the monic polynomial with roots 0, 1, 2 and
(3 ± √5)/2 has absolute value strictly less than one. -/
theorem five_factor {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 8/3) :
    |t*(t-1)*(t-2)*(t^2-3*t+1)| < 1 := by
  let y := t^2-3*t+2
  rw [show t*(t-1)*(t-2)*(t^2-3*t+1) = t*(y*(y-1)) by unfold y; ring]
  have low : -1/4 ≤ y := by unfold y; nlinarith [sq_nonneg (t-3/2)]
  have top : y ≤ 2 := by unfold y; nlinarith
  by_cases h : y ≤ 1
  · have b : |y*(y-1)| ≤ 5/16 := by
      rw [abs_le]
      constructor
      · nlinarith [sq_nonneg (y-1/2)]
      · nlinarith
    rw [abs_mul,abs_of_nonneg lo]
    exact (mul_le_mul hi b (abs_nonneg _) (by norm_num)).trans_lt (by norm_num)
  have e : t*(y-1) ≤ 8/27 := by
    by_cases a : t ≤ 1
    · unfold y
      nlinarith [mul_le_mul_of_nonneg_left (show t^2 ≤ t by nlinarith) lo,sq_nonneg (t-1/4)]
    have b : y - 1 ≤ 1/9 := by
      unfold y
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ t-1/3)
        (by linarith : t-8/3 ≤ 0)]
    exact (mul_le_mul hi b (by linarith) (by norm_num)).trans_eq (by norm_num)
  rw [abs_of_nonneg (mul_nonneg lo (mul_nonneg (by linarith) (by linarith)))]
  nlinarith [mul_le_mul_of_nonneg_left e (by linarith : 0 ≤ y)]

variable {n : ℕ} {z : ℂ}

theorem small_modulus (pos : 0 < n) (hz : z ∈ R n) (nz : z ≠ 0)
    (ub : ∀ σ : Aut, ‖σ z‖^2 ≤ 8/3) :
    let t := z*conj z
    t = 1 ∨ t = 2 ∨ t^2-3*t+1 = 0 := by
  intro t
  have m : t ∈ R n := mul_mem hz (conj_mem hz)
  have three : (3:ℂ) ∈ R n := by simp
  have two : (2:ℂ) ∈ R n := by simp
  have prod : t*(t-1)*(t-2)*(t^2-3*t+1) = 0 := by
    by_contra ne
    have mem : t*(t-1)*(t-2)*(t^2-3*t+1) ∈ R n :=
      mul_mem (mul_mem (mul_mem m (sub_mem m (one_mem _))) (sub_mem m two))
        (add_mem (sub_mem (pow_mem m 2) (mul_mem three m)) (one_mem _))
    obtain ⟨σ,h⟩ := large_embedding pos mem ne
    have e : σ t = ((‖σ z‖^2:ℝ) : ℂ) := (norm_sq_cast pos hz σ).symm
    have l := five_factor (sq_nonneg _) (ub σ)
    have f : σ (t*(t-1)*(t-2)*(t^2-3*t+1)) =
        (((‖σ z‖^2)*(‖σ z‖^2-1)*(‖σ z‖^2-2)*((‖σ z‖^2)^2-3*‖σ z‖^2+1):ℝ) : ℂ) := by
      simp [map_ofNat,e]
    rw [f,Complex.norm_real,Real.norm_eq_abs] at h
    exact l.not_ge h
  have nt : t ≠ 0 := mul_ne_zero nz (by simpa using nz)
  simpa only [mul_eq_zero,nt,false_or,sub_eq_zero,or_assoc] using prod

end CatLib.CyclotomicMean
