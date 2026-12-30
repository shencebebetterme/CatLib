/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:28:05 +08:00
-/
module

public import CatLib.Classification.RankFour.AdjointE8.Rotation

/-! # The diagonal entries and the cube of the mixed rotation -/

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


theorem pair_corner : c02*c20*h = -c00^2*(1+h) := by
  have t := H.corner
  rw [H.cross0,H.cross1,H.e_eq] at t
  linear_combination t

theorem pair_off : c12*c21 = -c00^2*(1+h) := by
  have t := H.off
  rw [H.cross0,H.cross1,H.cross11,H.e_eq] at t
  apply mul_right_cancel₀ H.h_ne
  linear_combination t

theorem pair_diag : c12*c20 = 1-2*c00^2 := by
  have t := H.diag
  rw [H.cross1,H.cross11,H.e_eq] at t
  apply mul_right_cancel₀ H.h_ne
  linear_combination t

theorem pair_swap : c02*c21 = 1-2*c00^2 := by
  have t := H.swap
  rw [H.cross0,H.cross11,H.e_eq] at t
  apply mul_right_cancel₀ H.h_ne
  linear_combination t

theorem diagonal : b11 = 1+c00 := by
  have t := H.square
  rw [H.cross0,H.cross1,H.cross11] at t
  apply mul_left_cancel₀ (pow_ne_zero 2 H.c00_ne)
  linear_combination t - c00*H.pair_corner

theorem last_h : b22*h = -b00-c00 := by
  simpa [H.e_eq,H.b12_eq_c00] using H.b22_h

theorem next_h : b21*h = -b00-(1+c00) := by
  simpa [H.e_eq,H.diagonal] using H.b21_h

theorem leading : c00*(b00-1) = b00 := by
  have t := H.bottom
  rw [H.first,H.diagonal,H.e_eq] at t
  apply mul_left_cancel₀ H.bottom_ne
  linear_combination -b00*t + b00*b21*H.last_h + (1-b00)*H.column_pair

theorem cube : h^3*z^2 = 1 := by
  have t := H.twisted
  rw [H.second,H.b12_eq_c00,H.e_eq] at t
  linear_combination -h*t + H.residual + c00*H.next_h +
    (b22*h-b00-c00)*H.last_h + H.leading

theorem nontrivial : 1+h ≠ 0 := by
  intro bad
  have t : h = -1 := by linear_combination bad
  have c := H.cube
  rw [t] at c
  apply H.cross_sq
  linear_combination -c

theorem c02_ne : c02 ≠ 0 := by
  have t : c02*c20*h ≠ 0 := H.pair_corner.symm ▸
    mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 H.c00_ne)) H.nontrivial
  exact left_ne_zero_of_mul (left_ne_zero_of_mul t)

theorem c12_ne : c12 ≠ 0 := by
  have t : c12*c21 ≠ 0 := H.pair_off.symm ▸
    mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 H.c00_ne)) H.nontrivial
  exact left_ne_zero_of_mul t

/-- The product hz is a cube root of z. Its inverse sum determines
the signed dimension of the trivalent simple. -/
theorem quadratic : c00^2 * (h*z)^2 + (1-2*c00^2)*(h*z) + c00^2 = 0 := by
  have t := H.phase
  rw [H.b12_eq_c00,H.cross0,H.cross1,H.cross11] at t
  linear_combination -h*t + c00^2*(H.next_h - H.last_h) + b22*h*H.pair_off -
    h*z*H.pair_swap

end Reduced

end Coefficients

end CatLib.RankFour.AdjointE8
