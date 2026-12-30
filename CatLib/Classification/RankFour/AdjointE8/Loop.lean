/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:25:58 +08:00
-/
module

public import CatLib.Classification.RankFour.AdjointE8.Coefficients

/-! # The vacuum coefficient of the trivalent generator -/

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

/-- The numerical input from the spherical structure. The loop
coefficient is determined only up to sign before using the pentagon. -/
structure Dimensions (M : Coefficients) (y : ℂ) : Prop where
  golden : M.a^2 + M.a = 1
  crossing : M.z^2 + M.a*M.z+1 = 0
  product : y^2 = (2+M.a)*y + 1
  square_loop : (M.b00*y)^2 = 1

namespace Dimensions
variable (H : M.Dimensions y)
include H
local notation "a" => M.a
local notation "z" => M.z
local notation "t" => M.b00

theorem top_ne : t ≠ 0 := by
  intro ht
  have q := H.square_loop
  simp [ht] at q

theorem dim_ne : y ≠ 0 := by
  intro ht
  have q := H.square_loop
  simp [ht] at q

theorem cross_ne : z ≠ 0 := by
  intro hz
  have q := H.crossing
  simp [hz] at q

theorem residual_ne : 1-t^2-t ≠ 0 := by
  intro bad
  have s : (2+a)*y*t = 1 := by
    apply mul_left_cancel₀ H.top_ne
    linear_combination H.square_loop - t^2 * H.product + bad
  have u : 3*a+4 = 0 := by
    linear_combination ((2+a)*y*t+1)*s - (2+a)^2 * H.square_loop - H.golden
  have v : (-5 : ℂ) = 0 := by linear_combination 9*H.golden - (3*a-1)*u
  norm_num at v

theorem double_ne : 2*t ≠ 1 := by
  intro ht
  have s : y^2 = 4 := by
    linear_combination 4*H.square_loop - (2*t+1)*y^2 * ht
  have r : (2+a)*y = 3 := by linear_combination s - H.product
  have u : 12*a+11 = 0 := by
    linear_combination ((2+a)*y+3)*r - (2+a)^2 * s - 4*H.golden
  have v : (-155 : ℂ) = 0 := by linear_combination 144*H.golden - (12*a+1)*u
  norm_num at v

theorem cross_sq : z^2 ≠ -1 := by
  intro hz
  have u : a*z = 0 := by linear_combination H.crossing - hz
  have ha := (mul_eq_zero.mp u).resolve_right H.cross_ne
  have q := H.golden
  simp [ha] at q

end Dimensions

/-- The two entries needed to perform the normalization are nonzero
in any initial choice of trivalent maps. -/
theorem Equations.normalizable (E : M.Equations) (H : M.Dimensions y) :
    M.b01 ≠ 0 ∧ M.b02 ≠ 0 := by
  refine ⟨fun bad => H.top_ne (by simpa [bad] using E.cup),fun bad => H.residual_ne ?_⟩
  rw [E.cup]
  have loop := E.loop
  rw [bad, E.cup] at loop
  linear_combination -loop

/-- Equations after fixing both scales at the vacuum. -/
structure Reduced (M : Coefficients) (y : ℂ) : Prop extends M.Equations, M.Dimensions y where
  first : M.b01 = 1
  second : M.b02 = 1

end Coefficients

end CatLib.RankFour.AdjointE8
