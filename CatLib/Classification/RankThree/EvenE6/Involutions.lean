/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 01:57:47 +08:00
-/
module

public import CatLib.Classification.RankThree.EvenE6.Scalars

/-! # The multiplicity-two blocks with one invertible input

The pentagons with two noninvertible inputs give three involutions.
The same scalar controls the commutation relation for every pair.
-/

@[expose] public section
namespace CatLib.EvenE6.Coordinates
set_option maxHeartbeats 1000000

variable {s : Coordinates} (P : s.Pentagon)
include P

theorem Pentagon.F_sq (h : s.Scalars) : s.F * s.F = 1 := by
  ext i j
  have a : s.yyx * s.F i 0 * s.F 0 j + (s.yyx * s.F i 1 * s.F 1 j + 0) =
      if i = j then 1 * s.yyx * 1 + 0 else 0 := by
    have v := P 1 1 2 2 2 0 2 2 2 0 0 i j 0 0
    fin_cases i <;> fin_cases j <;> exact v
  simpa only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,h.yyx,one_mul,add_zero] using a

theorem Pentagon.A_sq (h : s.Scalars) : s.A * s.A = 1 := by
  ext i j
  have a : (if i = j then s.xyy * 1 * s.yyx + 0 else 0) =
      s.A i 0 * s.A 0 j * 1 + (s.A i 1 * s.A 1 j * 1 + 0) := by
    have v := P 2 1 1 2 2 2 2 2 2 0 0 i 0 0 j
    fin_cases i <;> fin_cases j <;> exact v
  simpa only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,h.yyx,h.xyy,mul_one,add_zero]
    using a.symm

theorem Pentagon.B_sq (h : s.Scalars) : s.B * s.B = 1 := by
  ext i j
  have a : s.B i 0 * s.B 0 j * s.xyy + (s.B i 1 * s.B 1 j * s.xyy + 0) =
      if i = j then s.xyy * 1 * 1 + 0 else 0 := by
    have v := P 2 2 1 1 2 2 2 0 2 i 0 0 0 0 j
    fin_cases i <;> fin_cases j <;> exact v
  simpa only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply,h.xyy,mul_one,add_zero] using a

theorem Pentagon.FA (g : s.yxy = -1) : s.A * s.F = -(s.F * s.A) := by
  ext i j
  have a : s.yxy * s.F i 0 * s.A 0 j + (s.yxy * s.F i 1 * s.A 1 j + 0) =
      s.A i 0 * s.F 0 j * 1 + (s.A i 1 * s.F 1 j * 1 + 0) := by
    have v := P 1 2 1 2 2 2 2 2 2 0 0 i 0 j 0
    fin_cases i <;> fin_cases j <;> exact v
  simp only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.neg_apply]
  rw [g] at a
  linear_combination -a

theorem Pentagon.AB (g : s.yxy = -1) : s.B * s.A = -(s.A * s.B) := by
  ext i j
  have a : s.A i 0 * s.B 0 j * s.yxy + (s.A i 1 * s.B 1 j * s.yxy + 0) =
      s.B i 0 * s.A 0 j * 1 + (s.B i 1 * s.A 1 j * 1 + 0) := by
    have v := P 2 1 2 1 2 2 2 2 2 0 i 0 0 0 j
    fin_cases i <;> fin_cases j <;> exact v
  simp only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.neg_apply]
  rw [g] at a
  linear_combination -a

theorem Pentagon.FB (g : s.yxy = -1) : s.B * s.F = -(s.F * s.B) := by
  ext i j
  have a : s.F i 0 * s.yxy * s.B 0 j + (s.F i 1 * s.yxy * s.B 1 j + 0) =
      s.B i 0 * s.F 0 j * 1 + (s.B i 1 * s.F 1 j * 1 + 0) := by
    have v := P 1 2 2 1 2 2 2 2 2 0 i 0 0 j 0
    fin_cases i <;> fin_cases j <;> exact v
  simp only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.neg_apply]
  rw [g] at a
  linear_combination -a

end CatLib.EvenE6.Coordinates
