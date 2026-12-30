/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:26:55 +08:00
-/
module

public import CatLib.Classification.RankFour.AdjointE8.Loop

/-! # Fixing the trivalent rotation and the first column -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.AdjointE8
open CategoryTheory MonoidalCategory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096


namespace Coefficients
variable {M : Coefficients} {y : ℂ}

namespace Reduced
variable (H : M.Reduced y)
include H
local notation "a" => M.a
local notation "z" => M.z
local notation "e" => M.e
local notation "h" => M.h
local notation "b00" => M.b00
local notation "b01" => M.b01
local notation "b02" => M.b02
local notation "b10" => M.b10
local notation "b11" => M.b11
local notation "b12" => M.b12
local notation "b20" => M.b20
local notation "b21" => M.b21
local notation "b22" => M.b22
local notation "c00" => M.c00
local notation "c01" => M.c01
local notation "c02" => M.c02
local notation "c10" => M.c10
local notation "c11" => M.c11
local notation "c12" => M.c12
local notation "c20" => M.c20
local notation "c21" => M.c21
local notation "c22" => M.c22


theorem one : b10 * e = b00 := by simpa [H.first] using H.cup.symm

theorem residual : b20*h = 1-b00^2-b00 := by
  have t := H.loop
  rw [H.first,H.second,one_mul,one_mul,H.one] at t
  linear_combination t

theorem bottom_ne : b20 ≠ 0 := fun h0 => H.residual_ne (by rw [← H.residual,h0,zero_mul])

theorem h_ne : h ≠ 0 := fun h0 => H.residual_ne (by rw [← H.residual,h0,mul_zero])

theorem b12_eq : b12 = c00*e := by simpa [H.first,H.second] using H.left

theorem b22_h : b22*h = -b00-b12*e := by
  have t := H.top
  rw [H.first,H.second,one_mul,one_mul,mul_one] at t
  linear_combination t

theorem b21_h : b21*h = -b00-b11*e := by
  have t := H.middle
  rw [H.first,H.second,one_mul,one_mul,mul_one] at t
  linear_combination t

/-- A nontrivial rotation on the invariant trivalent line would give
a generator of dimension two. -/
theorem e_eq : e = 1 := by
  by_contra he
  have u : b11 = 0 :=
    (mul_eq_zero.mp (by simpa [H.first] using H.turn : b11*(e-1) = 0)).resolve_right
      (sub_ne_zero.mpr he)
  have v : b21*h = -b00 := by simpa [u] using H.b21_h
  have r := H.bottom
  simp only [u,H.first,zero_mul,one_mul,add_zero] at r
  have q : b00 * b12 * e = b00-1 := by
    linear_combination h*r - H.residual - b22*h*v + b00*H.b22_h
  have p : (1-b00^2-b00)*b12*e = -b00^2 := by
    linear_combination -e*h*H.extra + b21*h*H.one + b00*v +
      b20*h*e*H.b12_eq - b12*e*H.residual
  apply H.double_ne
  linear_combination b00*p - (1-b00^2-b00)*q

theorem first_col : b10 = b00 := by simpa [H.e_eq] using H.one

theorem cross0 : c01 = c00 := by
  have t := H.right
  rw [H.second,H.e_eq,one_mul,mul_one] at t
  exact (sub_eq_zero.mp t).symm

theorem cross1 : c10 = c00 := by
  have t := (mul_eq_zero.mp H.side).resolve_left H.bottom_ne
  simpa [H.e_eq] using (sub_eq_zero.mp t).symm

theorem cross11 : c11 = c00*h := by
  have t := H.centre
  rw [H.first_col,H.cross0] at t
  exact (sub_eq_zero.mp ((mul_eq_zero.mp t).resolve_left H.top_ne)).symm

theorem b12_eq_c00 : b12 = c00 := by simpa [H.e_eq] using H.b12_eq

theorem column_pair : b00*b21 = b20*c00 := by
  simpa [H.first_col,H.e_eq] using H.extra

theorem c00_ne : c00 ≠ 0 := by
  intro hg
  have t := H.column_pair
  rw [hg,mul_zero] at t
  have v := (mul_eq_zero.mp t).resolve_left H.top_ne
  apply H.bottom_ne
  simpa [H.first,v] using H.bottom

end Reduced

end Coefficients

end CatLib.RankFour.AdjointE8
