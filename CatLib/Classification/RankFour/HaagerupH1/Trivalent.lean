/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:50:03 +08:00
-/
module

public import CatLib.Classification.RankFour.HaagerupH1.Coordinates

/-! # All entries meeting a non-loop edge at the trivalent vertex -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.HaagerupH1
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096


namespace Cells.Coordinates
variable {p : Parameter} {M : Cells p} {t s : ℂ} (H : Coordinates M t s)
include H

theorem s1001 : M.S 1 0 0 1 = 1 / p.a := by
  have r : M.S 0 1 1 0 * M.S 1 0 0 1 = 1*1 := M.square0110
  rw [H.root,mul_one] at r
  exact (eq_div_iff p.a_ne).mpr ((mul_comm _ _).trans r)

theorem s1031 : M.S 1 0 3 1 = p.c / p.a := by
  have r : M.S 0 1 1 3 * M.S 1 0 3 1 = 1*p.c := M.square0113
  rw [H.next,one_mul] at r
  exact (eq_div_iff p.a_ne).mpr ((mul_comm _ _).trans r)

theorem s1331 : M.S 1 3 3 1 = -(p.c / p.a) := by
  have r := M.square1301
  rw [H.root,H.next,H.s1031] at r
  apply mul_right_cancel₀ p.a_ne
  linear_combination r

theorem s3113 : M.S 3 1 1 3 = -(p.a / p.c) := by
  have r := M.square1031
  rw [H.next,H.s1001,H.s1031] at r
  field_simp [p.a_ne] at r
  field_simp [p.c_ne]
  linear_combination r

theorem s3123 : M.S 3 1 2 3 = p.a := by
  have r : M.S 1 3 3 2 * M.S 3 1 2 3 = p.a*p.b := M.square1332
  rw [H.third,mul_comm p.a] at r
  exact mul_left_cancel₀ p.b_ne r

theorem s3133 : M.S 3 1 3 3 = p.a / t := by
  have r : M.S 1 3 3 3 * M.S 3 1 3 3 = p.a*p.c := M.square1333
  rw [H.loop,mul_assoc,mul_comm p.a] at r
  exact (eq_div_iff H.ne).mpr ((mul_comm _ _).trans (mul_left_cancel₀ p.c_ne r))

theorem s2333 : M.S 2 3 3 3 = t * (1 - p.weight s) := by
  have r := M.square3133
  rw [H.s3113,H.loop,H.s3123,H.s3133,H.center] at r
  field_simp [p.a_ne,p.c_ne,H.ne] at r
  apply mul_left_cancel₀ p.a_ne
  linear_combination r

theorem s2332 : M.S 2 3 3 2 = p.weight s - 1/p.c := by
  have r := M.square3123
  rw [H.s3113,H.third,H.s3123,H.s3133,H.s2333,p.b_eq] at r
  field_simp [p.a_ne,p.c_ne,H.ne] at r
  field_simp [p.c_ne]
  apply mul_left_cancel₀ p.a_ne
  linear_combination r

theorem s3233 : M.S 3 2 3 3 = p.c * (1-t^4*p.weight s)/(p.b*t) := by
  have r := M.square3313
  rw [H.s3133,H.s1331,H.third,H.center,H.loop] at r
  field_simp [p.a_ne,p.c_ne,H.ne] at r
  field_simp [p.b_ne,H.ne]
  linear_combination r

theorem s3223 : M.S 3 2 2 3 = (p.c^2*t^4*p.weight s - p.c)/p.b^2 := by
  have r := M.square3213
  rw [H.s3123,H.s1331,H.third,H.s3233,H.loop] at r
  field_simp [p.a_ne,p.b_ne,H.ne] at r
  field_simp [p.b_ne]
  linear_combination r + p.c * p.b_eq

end Cells.Coordinates

end CatLib.RankFour.HaagerupH1
