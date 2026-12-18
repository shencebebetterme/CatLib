/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 04:36:49 +08:00
-/
module

public import CatLib.NumberTheory.SmallHouse.CubicCheck
public import CatLib.LinearAlgebra.KroneckerCosine

/-! # The cubic with maximal square between four and eleven halves -/

@[expose] public section
noncomputable section
namespace CatLib.CyclotomicMean.Cubic
open Finset Filter Topology Polynomial
open scoped Classical
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

private theorem bounds {x y z : ℝ} {a b c : ℤ} (lo : 4 < x) (yp : 0 < y) (zp : 0 < z)
    (hx : x ≤ 11/2) (hy : y ≤ 11/2) (hz : z ≤ 11/2)
    (ha : (a:ℝ) = x+y+z) (hb : (b:ℝ) = x*y+y*z+z*x) (hc : (c:ℝ) = x*y*z) :
    5 ≤ a ∧ a ≤ 16 ∧ 0 ≤ b ∧ 3*b ≤ a^2 ∧ 44*a ≤ 363+4*b ∧
    0 < c ∧ 8*c+242*a ≤ 1331+44*b ∧ (12 < a ∨ 48+b < 8*a ∨ 64+4*b < 16*a+c) := by
  have xp : 0 < x := by linarith
  have u := sub_nonneg.mpr hx
  have v := sub_nonneg.mpr hy
  have w := sub_nonneg.mpr hz
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · have : (4:ℤ) < a := by exact_mod_cast (by linarith : (4:ℝ) < a)
    omega
  · have : a < (17:ℤ) := by exact_mod_cast (by linarith : (a:ℝ) < 17)
    omega
  · exact_mod_cast (by rw [hb]; positivity : (0:ℝ) ≤ b)
  · have : 3*(b:ℝ) ≤ (a:ℝ)^2 := by
      rw [ha,hb]
      nlinarith [sq_nonneg (x-y),sq_nonneg (y-z),sq_nonneg (z-x)]
    exact_mod_cast this
  · have : 44*(a:ℝ) ≤ 363+4*b := by
      linarith [mul_nonneg u v,mul_nonneg v w,mul_nonneg w u]
    exact_mod_cast this
  · exact_mod_cast (by rw [hc]; positivity : (0:ℝ) < c)
  · have : 8*(c:ℝ)+242*a ≤ 1331+44*b := by linarith [mul_nonneg (mul_nonneg u v) w]
    exact_mod_cast this
  · by_contra! h
    obtain ⟨h1,h2,h3⟩ := h
    have p : (0:ℝ) ≤ 12-a := sub_nonneg.mpr (by exact_mod_cast h1)
    have q : (0:ℝ) ≤ 48+b-8*a := sub_nonneg.mpr (by exact_mod_cast h2)
    have r : 16*(a:ℝ)+c ≤ 64+4*b := by exact_mod_cast h3
    rw [ha] at p
    rw [ha,hb] at q
    rw [ha,hb,hc] at r
    linarith only [pow_pos (sub_pos.mpr lo) 3,mul_nonneg p (sq_nonneg (x-4)),
      mul_nonneg q (sub_nonneg.mpr lo.le),r]

/-- The integral invariants supplied by a signed cyclic orbit force a
unique cubic for the three squares. -/
theorem unique {u v w : ℝ} {a b c k D : ℤ} (lo : 4 < u^2)
    (vp : 0 < v^2) (wp : 0 < w^2)
    (hu : u^2 ≤ 11/2) (hv : v^2 ≤ 11/2) (hw : w^2 ≤ 11/2)
    (ha : (a:ℝ) = u^2+v^2+w^2) (hb : (b:ℝ) = u^2*v^2+v^2*w^2+w^2*u^2)
    (hc : (c:ℝ) = u^2*v^2*w^2) (hk : (k:ℝ) = u*v+v*w+w*u)
    (hD : (D:ℝ) = (u^2-v^2)*(v^2-w^2)*(w^2-u^2)) (nd : D ≠ 0) :
    (u^2)^3 - 6*(u^2)^2 + 5*u^2 - 1 = 0 := by
  obtain ⟨al,au,bn,ub,lb,cn,cu,large⟩ := bounds lo vp wp hu hv hw ha hb hc
  have disc' : disc a b c = D*D := by
    apply Int.cast_injective (α := ℝ)
    unfold disc
    push_cast
    rw [ha,hb,hc,hD]
    ring
  have dp : 0 < disc a b c := by rw [disc',← sq]; exact sq_pos_of_ne_zero nd
  have kl : -a ≤ k := by
    have : -(a:ℝ) ≤ k := by linarith [sq_nonneg (u+v+w),sq_nonneg u,sq_nonneg v,sq_nonneg w]
    exact_mod_cast this
  have ku : k ≤ a := by
    have : (k:ℝ) ≤ a := by linarith [sq_nonneg (u-v),sq_nonneg (v-w),sq_nonneg (w-u)]
    exact_mod_cast this
  have eq : (k^2-b)^2 = 4*c*(a+2*k) := by
    apply Int.cast_injective (α := ℝ)
    push_cast
    rw [ha,hb,hc,hk]
    ring
  obtain ⟨rfl,rfl,rfl⟩ := coefficients a b c k al au bn ub lb cn cu large dp
    ⟨D,disc'⟩ (by omega) (by omega) eq
  norm_num at ha hb hc
  linear_combination -(u^2)^2 * ha + u^2 * hb - hc


open Real

/-- Identify the large root without numerical approximation. -/
theorem seventh {d : ℝ} (lo : 2 < d) (h : (d^2)^3 - 6*(d^2)^2 + 5*d^2 - 1 = 0) :
    d = 1 + 2*cos (2*π/7) := by
  let t := 2*π/7
  have pos : 0 < t := by unfold t; positivity
  have e : cos (3*t) = cos (2*(2*t)) := by
    rw [← cos_two_pi_sub (3*t),show 2*π - 3*t = 2*(2*t) by unfold t; ring]
  rw [cos_three_mul,cos_two_mul,cos_two_mul] at e
  have lt : cos t < 1 := by
    rw [← cos_zero]
    exact cos_lt_cos_of_nonneg_of_le_pi le_rfl (by unfold t; linarith [pi_pos]) pos
  have gt : 1/2 < cos t := by
    rw [← cos_pi_div_three]
    exact cos_lt_cos_of_nonneg_of_le_pi pos.le (by linarith [pi_pos]) (by unfold t; linarith [pi_pos])
  let v := 1+2*cos t
  have hv : 2 < v := by unfold v; linarith
  have r : v^3 - 2*v^2 - v + 1 = 0 := by
    apply (mul_eq_zero.mp (show (1-cos t)*(v^3 - 2*v^2 - v + 1) = 0 by
      unfold v
      linear_combination e)).resolve_left
    linarith
  have q : d^3 - 2*d^2 - d + 1 = 0 := by
    apply (mul_eq_zero.mp (show (d^3 - 2*d^2 - d + 1)*(d^3 + 2*d^2 - d - 1) = 0 by
      linear_combination h)).resolve_right
    nlinarith [pow_pos (by linarith : 0 < d) 3]
  have p : 0 < d^2 + d*v + v^2 - 2*d - 2*v - 1 := by
    nlinarith [mul_pos (sub_pos.mpr lo) (sub_pos.mpr hv),sq_nonneg (d-2),sq_nonneg (v-2)]
  exact sub_eq_zero.mp ((mul_eq_zero.mp
    (show (d-v)*(d^2+d*v+v^2-2*d-2*v-1) = 0 by linear_combination q-r)).resolve_right p.ne')

end CatLib.CyclotomicMean.Cubic
