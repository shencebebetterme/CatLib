/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:48:56 +08:00
-/
module

public import CatLib.Classification.RankFour.HaagerupH1.Squares

/-! # Two scalars for the squares incident to the leaf and the trivalent vertex -/

@[expose] public section
noncomputable section
namespace CatLib.RankFour.HaagerupH1
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 4096


namespace Parameter
variable (p : Parameter)

/-- An affine coordinate on the square at the trivalent vertex. -/
def weight (s : ℂ) : ℂ := ((2 * p.a + 1) * s + 4 - p.a) / 3

theorem weight_eq (s : ℂ) :
    (2 * p.c - 1) * p.weight s = p.c * (1 + p.b * s) := by
  unfold weight b c
  linear_combination (s - 2)/3 * p.sq

theorem two_c : 2 * p.c - 1 ≠ 0 := by
  intro e
  have eq : p.c = 1/2 := by linear_combination e/2
  have t := p.c_sq
  rw [eq] at t
  norm_num at t

theorem weight_one : p.weight 1 = (p.a + 5)/3 := by unfold weight; ring

end Parameter

namespace Cells
variable {p : Parameter} {M : Cells p}

/-- The three independent gauges on the non-loop edges. -/
structure Tree (M : Cells p) : Prop where
  root : M.S 0 1 1 0 = p.a
  next : M.S 0 1 1 3 = p.a
  third : M.S 1 3 3 2 = p.b

theorem nonzero (M : Cells p) :
    M.S 0 1 1 0 ≠ 0 ∧ M.S 0 1 1 3 ≠ 0 ∧ M.S 1 3 3 2 ≠ 0 ∧ M.S 1 3 3 3 ≠ 0 := by
  refine ⟨?_,?_,?_,?_⟩
  · apply left_ne_zero_of_mul (b := M.S 1 0 0 1)
    rw [M.square0110]
    exact mul_ne_zero (p.d_ne _) (p.d_ne _)
  · apply left_ne_zero_of_mul (b := M.S 1 0 3 1)
    rw [M.square0113]
    exact mul_ne_zero (p.d_ne _) (p.d_ne _)
  · apply left_ne_zero_of_mul (b := M.S 3 1 2 3)
    rw [M.square1332]
    exact mul_ne_zero (p.d_ne _) (p.d_ne _)
  · apply left_ne_zero_of_mul (b := M.S 3 1 3 3)
    rw [M.square1333]
    exact mul_ne_zero (p.d_ne _) (p.d_ne _)

/-- These two coordinates keep all of the unknowns in the flatness test. -/
structure Coordinates (M : Cells p) (t s : ℂ) : Prop extends Tree M where
  ne : t ≠ 0
  loop : M.S 1 3 3 3 = p.c * t
  center : M.S 3 3 3 3 = t^2 * p.weight s

theorem coordinates (h : Tree M) : ∃ t s, Coordinates M t s := by
  let t := M.S 1 3 3 3 / p.c
  have nt : t ≠ 0 := div_ne_zero M.nonzero.2.2.2 p.c_ne
  let s := ((2*p.c - 1) * M.S 3 3 3 3 / (p.c*t^2) - 1) / p.b
  refine ⟨t,s,h,nt,?_,?_⟩
  · exact (mul_div_cancel₀ _ p.c_ne).symm
  · apply mul_left_cancel₀ p.two_c
    rw [← mul_assoc,mul_comm _ (t ^ 2),mul_assoc,p.weight_eq]
    unfold s
    rw [mul_div_cancel₀ _ p.b_ne,add_sub_cancel]
    field_simp [p.c_ne,nt]

end Cells

end CatLib.RankFour.HaagerupH1
