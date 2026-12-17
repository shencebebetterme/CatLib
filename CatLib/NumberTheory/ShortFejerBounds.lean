/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 21:41:58 +08:00
-/
module

public import CatLib.NumberTheory.TwistMoments
public import Mathlib.Analysis.Complex.Basic

/-! # Explicit six- and seven-moment Fejér bounds on the unit circle -/

@[expose] public section
noncomputable section
namespace CatLib.TwistMoments
open scoped Classical
/-- A positive atomic measure of mass three on the circle whose first six
moments have real part one assigns at most `9/7` to the point one. -/
theorem cubic_circle_atom_bound {ι : Type*} [Fintype ι] (w : ι→ℝ) (z : ι→ℂ)
    (nonneg : ∀ i,0≤w i) (unit : ∀ i,‖z i‖=1) (mass : ∑ i,w i=3)
    (mom : ∀ k : ℕ,1≤k → k≤6 → ∑ i,w i*((z i)^k).re=1) :
    (∑ i,if z i=1 then w i else 0) ≤ 9/7 := by
  let x (i : ι) := (z i).re
  have eq (i : ι) (k : ℕ) : cosinePower k (x i) = ((z i)^k).re :=
    cosinePower_re (z i) (by rw [Complex.normSq_eq_norm_sq,unit,one_pow]) k
  let s := Finset.univ.filter fun i => z i=1
  have sub := six_moment_atom_bound w x nonneg s (fun i hi => by
    have hz := (Finset.mem_filter.mp hi).2
    simp [x,hz]) (by simpa [moment,cosinePower] using mass) (fun j lo hi => by
      simpa only [moment,eq] using mom j lo hi)
  simpa only [s,Finset.sum_filter] using sub

/-- A positive atomic measure of mass three on the circle whose first six
even moments have real part one assigns at most `9/7` to `{1,-1}`. -/
theorem cubic_twist_atom_bound {ι : Type*} [Fintype ι] (w : ι→ℝ) (z : ι→ℂ)
    (nonneg : ∀ i,0≤w i) (unit : ∀ i,‖z i‖=1) (mass : ∑ i,w i=3)
    (mom : ∀ k : ℕ,1≤k → k≤6 → ∑ i,w i*((z i)^(2*k)).re=1) :
    (∑ i,if (z i)^2=1 then w i else 0) ≤ 9/7 := by
  apply cubic_circle_atom_bound w (fun i => z i^2) nonneg (fun i => by simp [unit]) mass
  exact fun k lo hi => by simpa only [←pow_mul] using mom k lo hi

/-- For a mass-four measure with the first seven alternating moments, the
atom at one is at most 9/8. The degree-seven Fejér polynomial vanishes at
minus one and is nonnegative throughout the unit circle. -/
theorem unsquared_fejer_seven {ι : Type*} [Fintype ι] (w : ι → ℝ) (z : ι → ℂ)
    (pos : ∀ i, 0 ≤ w i) (unit : ∀ i, ‖z i‖ = 1) (mass : ∑ i, w i = 4)
    (moments : ∀ n : ℕ, 1 ≤ n → n ≤ 7 →
      ∑ i, w i * ((z i)^n).re = if Even n then 1 else 1/2) :
    (∑ i, if z i = 1 then w i else 0) ≤ 9/8 := by
  let x (i : ι) := (z i).re
  let F (a : ℝ) := 4*(1+a)*a^2*(2*a^2-1)^2
  have bound : 8*(∑ i, if z i=1 then w i else 0) ≤ ∑ i, w i*F (x i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    by_cases eq : z i=1
    · norm_num [eq,x,F,mul_comm]
    · rw [ite_eq_right eq,mul_zero]
      have lo := (abs_le.mp (Complex.abs_re_le_norm (z i))).1
      rw [unit] at lo
      exact mul_nonneg (pos i) (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
        (by dsimp [x]; linarith)) (sq_nonneg _)) (sq_nonneg _))
  have moment (n : ℕ) (lo : 1 ≤ n) (hi : n ≤ 7) :
      ∑ i, w i * cosinePower n (x i) = if Even n then 1 else 1/2 := by
    simpa only [x,fun i => cosinePower_re (z i) (by rw [Complex.normSq_eq_norm_sq,unit,one_pow]) n] using moments n lo hi
  have total : ∑ i, w i*F (x i) = 9 := by
    let t (n : ℕ) (i : ι) := w i * cosinePower n (x i)
    calc
      _ = ∑ i, (w i + (7/4)*t 1 i + (3/2)*t 2 i + (5/4)*t 3 i + t 4 i +
          (3/4)*t 5 i + (1/2)*t 6 i + (1/4)*t 7 i) := by
        apply Finset.sum_congr rfl
        intro i _
        simp [F,t,cosinePower]
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib,←Finset.mul_sum,mass,t,
          moment 1 (by decide) (by decide),moment 2 (by decide) (by decide),
          moment 3 (by decide) (by decide),moment 4 (by decide) (by decide),
          moment 5 (by decide) (by decide),moment 6 (by decide) (by decide),
          moment 7 (by decide) (by decide)]
        norm_num [show ¬Even (3:ℕ) by decide, show Even (4:ℕ) by decide,
          show ¬Even (5:ℕ) by decide, show Even (6:ℕ) by decide, show ¬Even (7:ℕ) by decide]
  linarith

/-- With the near-group moment bounds, a probability measure on the unit
circle has mass at most 46/144 at one. -/
theorem nearGroup_eleven_atom_bound {ι : Type*} [Fintype ι] (w : ι → ℝ) (z : ι → ℂ)
    (pos : ∀ i, 0 ≤ w i) (unit : ∀ i, ‖z i‖ = 1) (mass : ∑ i, w i = 1)
    (mom : ∀ n : ℕ, 1 ≤ n → n ≤ 11 →
      ∑ i, w i * ((z i)^n).re ≤ if 3 ∣ n then 1/2 else 1/6) :
    144 * (∑ i, if z i = 1 then w i else 0) ≤ 46 := by
  classical
  let F (x : ℝ) := 4 * (1+cosinePower 6 x) * (1+cosinePower 3 x) * (1+2*x)^2
  have re (i : ι) (n : ℕ) : cosinePower n (z i).re = ((z i)^n).re :=
    cosinePower_re (z i) (by rw [Complex.normSq_eq_norm_sq,unit,one_pow]) n
  have nonneg (i : ι) (n : ℕ) : 0 ≤ 1+cosinePower n (z i).re := by
    rw [re]
    have b := (abs_le.mp (Complex.abs_re_le_norm ((z i)^n))).1
    rw [norm_pow,unit,one_pow] at b
    linarith
  have le : 144 * (∑ i, if z i=1 then w i else 0) ≤ ∑ i, w i * F (z i).re := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h : z i = 1
    · norm_num [h,F,cosinePower,mul_comm]
    · rw [ite_eq_right h,mul_zero]
      exact mul_nonneg (pos i) (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
        (nonneg i 6)) (nonneg i 3)) (sq_nonneg _))
  let t (n : ℕ) (i : ι) := w i * cosinePower n (z i).re
  have exp (i : ι) : w i * F (z i).re =
      12*w i+22*t 1 i+20*t 2 i+18*t 3 i+16*t 4 i+14*t 5 i+12*t 6 i+10*t 7 i+8*t 8 i+6*t 9 i+4*t 10 i+2*t 11 i := by
    simp [F,t,cosinePower]
    ring
  have h (n : ℕ) (hn : 1 ≤ n) (hn' : n ≤ 11) :
      (∑ i,t n i) ≤ if 3 ∣ n then 1/2 else 1/6 := by
    simpa only [t,re] using mom n hn hn'
  simp only [exp,Finset.sum_add_distrib,←Finset.mul_sum,mass] at le
  have h1 := h 1 (by decide) (by decide)
  have h2 := h 2 (by decide) (by decide)
  have h3 := h 3 (by decide) (by decide)
  have h4 := h 4 (by decide) (by decide)
  have h5 := h 5 (by decide) (by decide)
  have h6 := h 6 (by decide) (by decide)
  have h7 := h 7 (by decide) (by decide)
  have h8 := h 8 (by decide) (by decide)
  have h9 := h 9 (by decide) (by decide)
  have h10 := h 10 (by decide) (by decide)
  have h11 := h 11 (by decide) (by decide)
  norm_num at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  linarith

/-- The forced codegree mass from the four summands of induction of the
unit, combined with the eleven-moment bound, gives the sharp cutoff six. -/
theorem nearGroup_coefficient_le_six_of_moments {ι : Type*} [Fintype ι]
    (m : ℕ) (w : ι → ℝ) (z : ι → ℂ)
    (pos : ∀ i, 0 ≤ w i) (unit : ∀ i, ‖z i‖ = 1) (mass : ∑ i,w i=1)
    (low : 1/3-2/(3*((m:ℝ)^2+12)) ≤ ∑ i,if z i=1 then w i else 0)
    (mom : ∀ n : ℕ, 1 ≤ n → n ≤ 11 →
      ∑ i,w i*((z i)^n).re ≤ if 3 ∣ n then 1/2 else 1/6) : m ≤ 6 := by
  have h := nearGroup_eleven_atom_bound w z pos unit mass mom
  have numeric : 1/72 ≤ 2/(3*((m:ℝ)^2+12)) := by linarith only [low,h]
  have b := (le_div_iff₀ (by positivity : (0:ℝ)<3*((m:ℝ)^2+12))).mp numeric
  by_contra! bad
  have bad' : 7 ≤ (m:ℝ) := by exact_mod_cast bad
  nlinarith [sq_nonneg ((m:ℝ)-7)]

end CatLib.TwistMoments
