/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 11:45:16 +08:00
-/
module

public import CatLib.Models.SlTwo.E8Scalars
public import CatLib.Models.SlTwo.RacahComparison
import all Mathlib.Data.List.Sort

/-! # Boundary and reflected E₈ recoupling coefficients

A right unit computes each boundary sum without expanding factorials.
Reflecting the bounds gives the companion entry, with the parity of
the shift determining the sign.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.SU2.E8
open Racah
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

private theorem boundary (a b d : Weight 28) (l u : List ℤ)
    (h : (channels 28).allows a b d)
    (w : profile a b 0 d d b = (0,l,u)) :
    Real.sqrt (qdim 28 d * qdim 28 b) * amplitude 28 l u = 1 := by
  have e := racahF_right 28 a b d h
  rw [profile_entry 28 _ _ _ _ _ _ h (by simp [allows_iff]) (by simp [allows_iff]) h,w] at e
  exact_mod_cast (by simpa [value] using e :
    ((Real.sqrt (qdim 28 d * qdim 28 b) * amplitude 28 l u : ℝ) : ℂ) = 1)

private theorem paired_boundary (a b d : Weight 28) (l u : List ℤ)
    (h : (channels 28).allows a b d)
    (w : profile a b 0 d d b = (0,l,u)) (db : qdim 28 b = dim) (dd : qdim 28 d = dim) :
    amplitude 28 l u = dim⁻¹ := by
  have e := boundary a b d l u h w
  simp only [db, dd, ← sq, Real.sqrt_sq dim_pos.le] at e
  exact eq_inv_of_mul_eq_one_right e

theorem reflected {l u : List ℤ} {z : ℝ} (h : amplitude 28 l u = z) :
    amplitude 28 u l = z := by
  have e := amplitude_reflect 28 l u 0
  simpa [h] using e

theorem corner_base : amplitude 28 [0,0,0,0] [0,0,0,28] = 1 := by
  have h := boundary 0 0 0 [0,0,0,0] [0,0,0,28] (by decide) (by decide +kernel)
  simpa using h

theorem cap_base : amplitude 28 [0,0,0,0] [0,0,10,18] = dim⁻¹ :=
  paired_boundary 0 10 10 [0,0,0,0] [0,0,10,18] (by decide) (by decide +kernel) dim_ten dim_ten

theorem unit_base : amplitude 28 [0,0,0,10] [0,0,0,18] = invRoot := by
  have h := boundary 10 0 10 [0,0,0,10] [0,0,0,18] (by decide) (by decide +kernel)
  rw [dim_ten, qdim_zero, mul_one] at h
  exact eq_inv_of_mul_eq_one_right h

theorem lower_base : amplitude 28 [0,0,5,5] [0,0,5,13] = dim⁻¹ :=
  paired_boundary 10 10 10 [0,0,5,5] [0,0,5,13] (by decide) (by decide +kernel) dim_ten dim_ten

theorem upper_base : amplitude 28 [0,0,1,9] [0,0,9,9] = dim⁻¹ :=
  paired_boundary 10 10 18 [0,0,1,9] [0,0,9,9] (by decide) (by decide +kernel) dim_ten dim_eighteen

theorem ten_base : amplitude 28 [0,0,0,0] [5,5,5,13] = -centerTen / dim := by
  rw [eq_div_iff dim_pos.ne', mul_comm, dim, ten]
  unfold centerTen
  ring

theorem ten_opposite : amplitude 28 [0,0,0,8] [5,5,5,5] = centerTen / dim := by
  have h := amplitude_reflect 28 [0,0,0,0] [5,5,5,13] 5
  rw [ten_base] at h
  change amplitude 28 [0,0,0,8] [5,5,5,5] = _ at h
  rw [h]
  norm_num
  ring

theorem mixed_base : amplitude 28 [0,0,4,4] [1,5,5,9] = (-1/2) / dim := by
  rw [eq_div_iff dim_pos.ne', mul_comm, dim, mixed]

theorem mixed_opposite : amplitude 28 [0,4,4,8] [1,1,5,5] = (1/2) / dim := by
  have h := amplitude_reflect 28 [0,0,4,4] [1,5,5,9] 1
  rw [mixed_base] at h
  change amplitude 28 [0,4,4,8] [1,1,5,5] = _ at h
  rw [h]
  norm_num
  ring

theorem eighteen_base : amplitude 28 [0,0,0,0] [1,9,9,9] = -centerEighteen / dim := by
  rw [eq_div_iff dim_pos.ne', mul_comm, dim, eighteen]
  unfold centerEighteen
  ring

theorem eighteen_opposite : amplitude 28 [0,8,8,8] [1,1,1,1] = centerEighteen / dim := by
  have h := amplitude_reflect 28 [0,0,0,0] [1,9,9,9] 1
  rw [eighteen_base] at h
  change amplitude 28 [0,8,8,8] [1,1,1,1] = _ at h
  rw [h]
  norm_num
  ring

/-- The exponent counts internal edges of weight ten or eighteen. -/
def table (n : ℕ) (p : ℤ × List ℤ × List ℤ) : ℂ := value 28 (dim^n) p

variable {l u : List ℤ} {z : ℝ}

theorem scale_zero (h : amplitude 28 l u = z) : table 0 (0,l,u) = (z : ℂ) := by
  simp [table, value, h]

theorem scale_unit (h : amplitude 28 l u = invRoot) : table 1 (0,l,u) = 1 := by
  simp [table, value, h, invRoot, (Real.sqrt_pos.mpr dim_pos).ne']

theorem scale_one (s : ℤ) (h : amplitude 28 l u = dim⁻¹) :
    table 1 (s,l,u) = (-1 : ℂ)^s * (invRoot : ℂ) := by
  have q : Real.sqrt dim * dim⁻¹ = invRoot := by
    have e := Real.sqrt_pos.mpr dim_pos
    rw [← Real.sq_sqrt dim_pos.le, Real.sqrt_sq e.le]
    unfold invRoot
    field_simp
  simp only [table, value, h, pow_one, mul_assoc, q]
  push_cast
  rfl

theorem scale_two (s : ℤ) (h : amplitude 28 l u = dim⁻¹) :
    table 2 (s,l,u) = (-1 : ℂ)^s := by
  simp [table, value, h, Real.sqrt_sq dim_pos.le, dim_pos.ne']

theorem scale_interior (h : amplitude 28 l u = z / dim) :
    table 2 (1,l,u) = -(z : ℂ) := by
  simp only [table, value, Real.sqrt_sq dim_pos.le, h, zpow_one]
  rw [mul_assoc, mul_div_cancel₀ _ dim_pos.ne']
  simp

end CatLib.SlTwo.SU2.E8
