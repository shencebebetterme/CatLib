/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:42:31 +08:00
-/
module

public import CatLib.Classification.RankFive.Cubic.Ranges
public import CatLib.NumberTheory.CyclicCubicOrder
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Tactic.LinearCombination

/-! # A positive cubic orbit and its normalized coefficients -/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.Cubic
open CyclicCubic Census
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

/-- The three real conjugates, in cyclic order starting at the Perron value. -/
structure Orbit (r t : ℕ) where
  values : Triple
  rows : Complement r t
  big : 17 < values 0
  positive : ∀ i, 0 < values i
  top : ∀ i, values i ≤ values 0
  reciprocal : tr values⁻¹ + ((r : ℝ)⁻¹ + (t : ℝ)⁻¹) = 1

namespace Orbit
variable {r t : ℕ} (P : Orbit r t)
local notation "L" => (Nat.lcm r t : ℝ)
local notation "Z" => (mass r t : ℝ)

/-- Divide by the common period of the two integral codegrees. -/
def scaled : Triple := fun i => P.values i / L

theorem mass_eq : tr P.values⁻¹ * L = Z := by
  have v := Nat.mul_le_mul_left (Nat.lcm r t / r) (P.rows.low)
  have w := Nat.mul_le_mul_left (Nat.lcm r t / t) (P.rows.low.trans P.rows.ord)
  rw [Nat.div_mul_cancel (Nat.dvd_lcm_left _ _)] at v
  rw [Nat.div_mul_cancel (Nat.dvd_lcm_right _ _)] at w
  unfold mass
  rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),
    Nat.cast_div_charZero (Nat.dvd_lcm_left _ _),Nat.cast_div_charZero (Nat.dvd_lcm_right _ _)]
  simp only [div_eq_mul_inv]
  linear_combination L * P.reciprocal

theorem trace_low : (5:ℝ) / 12 ≤ tr P.values⁻¹ := by
  have h : 5*L ≤ 12*Z := by exact_mod_cast P.rows.bounds.1
  rw [← P.mass_eq] at h
  have lp : 0 < L := by exact_mod_cast P.rows.period_pos
  apply (mul_le_mul_iff_left₀ lp).mp
  linarith

theorem scale_pos (i : Fin 3) : 0 < P.scaled i :=
  div_pos (P.positive i) (by exact_mod_cast P.rows.period_pos)

theorem scale_spread : 0 < spread P.scaled := by
  refine (spread_nonneg _).lt_of_ne fun h => ?_
  obtain ⟨a,b⟩ := spread_zero _ h.symm
  have lp : L ≠ 0 := by exact_mod_cast P.rows.period_pos.ne'
  have e := (div_left_inj' lp).mp a
  have f := (div_left_inj' lp).mp b
  have w := P.trace_low
  simp only [tr,Pi.inv_apply,← f,← e] at w
  have p := P.positive 0
  field_simp at w
  linarith [P.big]

theorem scale_trace : tr P.values = tr P.scaled * L := by
  have lp : L ≠ 0 := by exact_mod_cast P.rows.period_pos.ne'
  unfold tr scaled
  field_simp

theorem scale_norm : norm P.values = L^3 * norm P.scaled := by
  have lp : L ≠ 0 := by exact_mod_cast P.rows.period_pos.ne'
  unfold norm scaled
  field_simp

theorem scale_middle : middle P.values = L^2 * middle P.scaled := by
  have lp : L ≠ 0 := by exact_mod_cast P.rows.period_pos.ne'
  unfold middle scaled
  field_simp

theorem middle_eq : middle P.scaled = Z * norm P.scaled := by
  have lp : L ≠ 0 := by exact_mod_cast P.rows.period_pos.ne'
  have p := P.positive 0
  have q := P.positive 1
  have w := P.positive 2
  rw [← P.mass_eq]
  simp only [tr,norm,middle,scaled,Pi.inv_apply]
  field_simp
  ring

theorem spread_eq :
    Z^2 * norm P.scaled = spread P.values⁻¹ * L^2 * norm P.scaled + 3*tr P.scaled := by
  have lp : L ≠ 0 := by exact_mod_cast P.rows.period_pos.ne'
  have p := P.positive 0
  have q := P.positive 1
  have w := P.positive 2
  rw [← P.mass_eq,spread]
  have h : middle P.values⁻¹ * L^2 * norm P.scaled = tr P.scaled := by
    simp only [middle,Pi.inv_apply,scaled,norm,tr]
    field_simp
    ring
  linear_combination 3*h

theorem cap_trace {H : ℝ} (h : P.values 0 ≤ H) : tr P.values * H ≤ H^2 + middle P.values := by
  have h₀ := P.positive 0
  have h₁ := P.positive 1
  have h₂ := P.positive 2
  apply (mul_le_mul_iff_left₀ (h₀.trans_le h)).mp
  have w := mul_nonneg (mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr ((P.top 1).trans h)))
    (sub_nonneg.mpr ((P.top 2).trans h))
  unfold tr middle
  linarith only [w,mul_pos (mul_pos h₀ h₁) h₂]

end Orbit

end CatLib.RankFive.Cubic
