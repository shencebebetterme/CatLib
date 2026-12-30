/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:58:26 +08:00
-/
module

public import CatLib.Classification.RankFour.HaagerupH1.Exponents

/-! # The remaining edge signs on the H₁ graph -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.HaagerupH1
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096


namespace Parameter

variable (p : Parameter)

/-- Squared weight of the mixed pair of loops. -/
def square : ℂ := p.b*p.c - 2*p.c + p.weight 1 ^ 2

theorem square_ne : p.square ≠ 0 := by
  intro h
  have e : 29*p.a + 37 = 0 := by
    rw [square,p.weight_one,b,c] at h
    linear_combination 9*h - 10*p.sq
  have d : p.a = -37/29 := by linear_combination e/29
  have r := p.sq
  rw [d] at r
  norm_num at r

theorem weight_ne : p.weight 1 ≠ 1 := by
  intro e
  rw [p.weight_one] at e
  apply p.c_ne
  unfold c
  linear_combination 3*e

end Parameter

namespace Cells
variable {p : Parameter} {M : Cells p}

namespace Coordinates
variable {t : ℂ} (H : Coordinates M t 1) (e : t^2 = 1)
include H

theorem mixed_ne : M.S 2 3 3 3 ≠ 0 := by
  rw [H.s2333]
  exact mul_ne_zero H.ne (sub_ne_zero.mpr p.weight_ne.symm)

include e in
theorem square_right : M.S 2 3 2 3 ^ 2 = p.square := by
  have r : M.S 3 1 3 3 * M.S 1 3 3 3 + M.S 3 2 3 3 * M.S 2 3 3 3 +
      M.S 3 3 3 3 * M.S 3 3 3 3 = p.c * p.c := M.square3333
  have u : M.S 2 3 2 3 * M.S 2 3 2 3 + M.S 2 3 3 3 * M.S 3 2 3 3 = p.b*p.c := M.square2333
  have m : M.S 3 1 3 3 * M.S 1 3 3 3 = p.a * p.c :=
    (mul_comm _ _).trans M.square1333
  rw [H.center,e,one_mul,m] at r
  unfold Parameter.square
  have a : p.a + 2 = p.c := rfl
  linear_combination u - r + p.c * a

omit H in
theorem square_equal : M.S 2 2 3 3 ^ 2 = M.S 2 3 2 3 ^ 2 := by
  have f : M.S 2 2 2 3 * M.S 2 2 3 2 + M.S 2 2 3 3 * M.S 2 2 3 3 = p.b*p.c := M.square2223
  have g : M.S 2 3 2 3 * M.S 2 3 2 3 + M.S 2 3 3 3 * M.S 3 2 3 3 = p.b*p.c := M.square2333
  apply mul_left_cancel₀ (mul_ne_zero p.b_ne p.c_ne)
  linear_combination M.S 2 3 2 3 ^ 2 * f - M.S 2 2 3 3 ^ 2 * g -
    M.S 2 2 3 2 * M.S 2 3 2 3 * M.square2233 + M.S 2 2 3 3 * M.S 3 2 3 3 * M.square2323

end Coordinates
end Cells

end CatLib.RankFour.HaagerupH1
