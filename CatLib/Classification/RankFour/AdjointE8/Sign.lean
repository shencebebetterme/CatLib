/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:29:20 +08:00
-/
module

public import CatLib.Classification.RankFour.AdjointE8.Cube

/-! # The sign of the pivotal loop on the trivalent generator -/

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

private theorem triple_angle {q r z a : ℂ} (nz : z ≠ 0)
    (sq : r^2 - q*r + 1 = 0) (cube : r^3 = z)
    (quad : z^2+a*z+1 = 0) : q^3-3*q+a = 0 := by
  have u : z^2-(q^3-3*q)*z+1 = 0 := by
    rw [← cube]
    linear_combination (r^4+q*r^3+(q^2-1)*r^2+q*r+1)*sq
  apply mul_right_cancel₀ nz
  linear_combination quad - u

private theorem exclude_negative {a y : ℂ} (gold : a^2+a=1)
    (prod : y^2 = (2+a)*y+1) (ny : y ≠ 0) :
    (-(4+a)*y)^3-3*(-(4+a)*y)+a ≠ 0 := by
  intro h
  have p : (-a*y)^3-3*(-a*y)+a = 0 := by
    linear_combination -a^3*(a+y+2)*prod -
      (a^3*y+a^2*(3*y+1)+a*(3*y+1))*gold
  let k := 19+9*a
  have u : k*y^2 = 3 := by
    apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (-4 : ℂ) ≠ 0) ny)
    dsimp only [k]
    linear_combination h - p + 12*y^3*gold
  have v : 3-k = k*(2+a)*y := by linear_combination k*prod - u
  have w : -18*a-29 = 0 := by
    dsimp only [k] at u v ⊢
    linear_combination (3-(19+9*a)+(19+9*a)*(2+a)*y)*v +
      (19+9*a)*(2+a)^2*u + (27*a+57)*gold
  have bad : (-5 : ℂ) = 0 := by linear_combination 324*gold + (18*a-11)*w
  norm_num at bad

variable (H : M.Reduced y)
include H
local notation "a" => M.a
local notation "z" => M.z
local notation "t" => M.b00
local notation "g" => M.c00
local notation "r" => (M.h*M.z)

theorem phase_cube : r^3 = z := by
  linear_combination z*H.cube

theorem signed (x : ℂ) (tx : t*x = 1) :
    (1+2*x-x^2)^3 - 3*(1+2*x-x^2) + a = 0 := by
  have inv : g*(1-x) = 1 := by
    apply mul_left_cancel₀ H.top_ne
    linear_combination H.leading - g*tx
  apply triple_angle H.cross_ne _ H.phase_cube H.crossing
  apply mul_left_cancel₀ (pow_ne_zero 2 H.c00_ne)
  linear_combination H.quadratic + r*(g*(1-x)+1)*inv

/-- The Frobenius–Schur sign is forced by the mixed pentagon. -/
theorem oriented : t*y = 1 := by
  rcases sq_eq_one_iff.mp H.square_loop with w|w
  · exact w
  have neg := H.signed (-y) (by linear_combination -w)
  have q : 1+2*(-y)-(-y)^2 = -(4+a)*y := by linear_combination -H.product
  rw [q] at neg
  exact (exclude_negative H.golden H.product H.dim_ne neg).elim

end Reduced

end Coefficients

end CatLib.RankFour.AdjointE8
