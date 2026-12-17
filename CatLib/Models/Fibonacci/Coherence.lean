/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 16:48:57 +08:00
-/
module

public import CatLib.Models.Fibonacci.Symbols

/-! # Pentagon and hexagon for the Fibonacci recoupling coefficients

The labels take just two values. After expanding the intermediate-channel sum,
the nontrivial entries reduce to `s² = u`, `u² = 1 - u` and `q² = -u*q - 1`.
-/

@[expose] public section

noncomputable section

namespace CatLib.Fibonacci

open Label

set_option maxHeartbeats 4000000 in
/-- Matrix entries of the pentagon with external labels `a,b,c,d`, total
charge `e`, initial channels `x,p`, and final channels `z,t`. -/
theorem pentagon (a b c d e x p z t : Label) :
    ∑ y, F a b c p x y * F a y d e p t * F b c d t y z =
      F x c d e p z * F a b z e x t := by
  rw [sum_labels]
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;>
    cases x <;> cases p <;> cases z <;> cases t <;>
    simp [F, allowed] <;> grind [s_sq, u_sq]

set_option maxHeartbeats 1000000 in
/-- Cross `a` past `b ⊗ c`, or cross it past the two factors one at a time. -/
theorem hexagon_forward (a b c d x y : Label) :
    ∑ z, F a b c d x z * R a z d * F b c a d z y =
      R a b x * F b a c d x y * R a c y := by
  rw [sum_labels]
  cases a <;> cases b <;> cases c <;> cases d <;> cases x <;> cases y <;>
    simp [F, R, braiding, allowed] <;> grind [q_sq, s_sq, u_sq]

set_option maxHeartbeats 1000000 in
/-- Cross `a ⊗ b` past `c`. The inverse associator uses the transpose of the
real orthogonal F-matrix in this gauge. -/
theorem hexagon_reverse (a b c d x y : Label) :
    ∑ z, F a b c d z x * R z c d * F c a b d y z =
      R b c x * F a c b d y x * R a c y := by
  rw [sum_labels]
  cases a <;> cases b <;> cases c <;> cases d <;> cases x <;> cases y <;>
    simp [F, R, braiding, allowed] <;> grind [q_sq, s_sq, u_sq]

set_option maxHeartbeats 1000000 in
/-- Each admissible row has squared norm one, and distinct rows are orthogonal. -/
theorem orthogonal_rows (a b c d x y : Label) :
    ∑ z, F a b c d x z * F a b c d y z =
      if x = y ∧ (allowed a b x && allowed x c d) then 1 else 0 := by
  rw [sum_labels]
  cases a <;> cases b <;> cases c <;> cases d <;> cases x <;> cases y <;>
    simp [F, allowed] <;> grind [u_sq, s_sq]

set_option maxHeartbeats 1000000 in
/-- Each admissible column has squared norm one, and distinct columns are orthogonal. -/
theorem orthogonal_columns (a b c d x y : Label) :
    ∑ z, F a b c d z x * F a b c d z y =
      if x = y ∧ (allowed b c x && allowed a x d) then 1 else 0 := by
  rw [sum_labels]
  cases a <;> cases b <;> cases c <;> cases d <;> cases x <;> cases y <;>
    simp [F, allowed] <;> grind [u_sq, s_sq]

/-- The triangle on homogeneous objects is the identity on each admissible channel. -/
theorem tensorUnit_associator (a b c : Label) (h : allowed a b c) :
    F a vacuum b c a b = 1 := by
  cases a <;> cases b <;> cases c <;> simp_all [F, allowed]

/-- Both self-dual labels have nonzero vacuum-to-vacuum recoupling coefficient. -/
theorem F_vacuum_ne_zero (a : Label) : F a a a a vacuum vacuum ≠ 0 := by
  cases a <;> simp [F, allowed]
  intro h
  simpa [h] using u_sq

end CatLib.Fibonacci
