/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:50:21 +08:00
-/
module

public import CatLib.Classification.RankFive.NearGroupFour.Klein

/-! # The three nontrivial core entries on the Klein plane -/

@[expose] public section
noncomputable section
namespace CatLib.NearGroupFour.Klein
open FusionMultiplicity.NearGroup
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

private theorem axis_value {d x y z : ℂ} (mass : d ^ 2 + 2 * d = 1)
    (sq : x ^ 2 = 1) (sum : x+y+z = -d)
    (zero : y ^ 2 + z ^ 2 = 0) (four : y ^ 4 = -1) : x = 1 := by
  rcases sq_eq_one_iff.mp sq with e|e
  · exact e
  subst x
  have yz : (d-1) ^ 2 = 2 * y * z := by
    linear_combination (d-1-y-z) * sum + zero
  have m : (d-1) ^ 2 = 2-4*d := by linear_combination mass
  have q : (d-1) ^ 4 = 4 := by
    linear_combination ((d-1)^2+2*y*z) * yz + 4*y^2 * zero - 4 * four
  have t : d^2 = d := by
    linear_combination (q - ((d-1)^2+2-4*d) * m) / 16
  have r : d = 1/3 := by linear_combination (mass-t) / 3
  norm_num [r] at t

variable {p : Scalars Plane} (h : p.Equations)

include h in
theorem core_relation (i : Plane) (hi : i ≠ 0) : p.phase i * (2 * p.core i) ^ 2 = 1 := by
  have eq := h.opposite i hi
  rw [neg,frame.card] at eq
  norm_num at eq
  linear_combination 4 * eq

variable (axis : p.pair diag diag = 1)
include h axis

theorem first_square : p.phase first ^ 2 = -1 :=
  (h.phase_square _).trans (nonalternating h axis)

theorem core_sum :
    2 * p.core diag + 2 * p.core first + 2 * p.core second = -(2 * p.vacuum) := by
  have s := h.core_sum
  rw [frame.sum,h.origin] at s
  change p.turn * (-p.vacuum + p.core diag + p.core first + p.core second) = _ at s
  linear_combination 4 * s - 2 * (-p.vacuum + p.core diag + p.core first + p.core second) *
    turn h axis

theorem diag_core : 2 * p.core diag = 1 := by
  have a := first_square h axis
  have r := core_relation h first (by decide)
  have q := core_relation h second (by decide)
  rw [second_phase h axis] at q
  refine axis_value (frame.mass h) ?_ (core_sum h axis) ?_ ?_
  · exact (frame.core_square h axis).trans (diag_phase h axis)
  · have nz : p.phase first ≠ 0 := by intro e; norm_num [e] at a
    apply mul_left_cancel₀ nz
    linear_combination r - q
  · linear_combination (2 * p.core first)^4 * a - (p.phase first * (2 * p.core first)^2 + 1) * r

theorem off_axis_ne : p.core first + p.core second ≠ 0 := by
  intro z
  have s := core_sum h axis
  rw [diag_core h axis] at s
  have t : 2 * p.vacuum = -1 := by linear_combination s - 2 * z
  have m := frame.mass h
  norm_num [t] at m

end CatLib.NearGroupFour.Klein
