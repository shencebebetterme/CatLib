/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:56:48 +08:00
-/
module

public import CatLib.Classification.RankFive.Involution.Bounds
public import CatLib.Classification.RankFive.Involution.Small

/-!
# Excluding the large integral codegrees of a mixed involution

The norm estimate alone suffices above twelve. At eleven the odd trace
identity strengthens the joint estimate. The arithmetic possibilities
already exclude twelve. Compare S. Palcoux, *Grothendieck rings of
complex fusion categories: rank 5*, hexagon:2611.00986v3, §10, p. 19.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.InvolutionOrbit.Orbit
open CategoryTheory
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {C : Type*} [Category* C] [FusionCategory ℂ C] [Fintype (SimpleClass C)]
    {o : InvolutionOrbit C} (q : Orbit o)
local notation "D" => fusionGlobalFPDim (C := C) ℂ

theorem delta_pos (pu : IsPseudoUnitary C) : 0 < q.delta :=
  sub_pos.mpr (one_div_lt_one_div_of_lt q.otherD_pos (q.otherD_lt pu))

private theorem product_bound (pu : IsPseudoUnitary C) {b : ℝ}
    (hb : 0 < b) (le : b ≤ q.f) :
    (1/D) * (1/q.otherD) ≤ 1/(b^2) := by
  have e := (pow_le_pow_left₀ hb.le le 2).trans (q.norm_bound pu)
  rw [div_mul_div_comm,one_mul]
  exact one_div_le_one_div_of_le (by positivity) e

namespace TraceBounds

variable {q} {a b : ℝ} (h : q.TraceBounds a b)
include h

theorem not_eleven (pu : IsPseudoUnitary C) (eq : q.f = 11) : False := by
  have f11 : (q.f : ℝ) = 11 := by exact_mod_cast eq
  have norm := q.product_bound pu (show (0:ℝ) < 11 by norm_num) f11.ge
  have s := q.delta_sq
  rw [f11] at s
  have bound : 1/(D*q.otherD) ≤ 1/11^2 := by simpa only [div_mul_div_comm,one_mul] using norm
  have sq : (9/25)^2 < q.delta^2 := by linarith only [s,bound]
  have gap : 9/25 < q.delta := by nlinarith only [q.delta_pos pu,sq]
  have y : 3/8 < 1/q.otherD := by
    have col := q.column_moments.1
    rw [f11] at col
    unfold delta at gap
    linarith only [col,gap]
  have x : 1/D < 1/45 := by
    by_contra! low
    nlinarith only [norm,y,low]
  have tr : weight a b o.w o.z D < 1/3 := by nlinarith only [h.norm,x]
  have g := h.gamma_odd (by rw [eq]; decide)
  rw [f11] at g
  rcases h.joint.second with weak|five
  · linarith only [weak,sq]
  · linarith only [five,g,gap,tr]

theorem below_thirteen (pu : IsPseudoUnitary C) : q.f < 13 := by
  by_contra! ge
  have large : (13:ℝ) ≤ q.f := by exact_mod_cast ge
  have norm := q.product_bound pu (show (0:ℝ) < 13 by norm_num) large
  have bound : 1/(D*q.otherD) ≤ 1/13^2 := by simpa only [div_mul_div_comm,one_mul] using norm
  have small := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 13) large
  have s : 11/26 ≤ 1/2 - 1/(q.f : ℝ) := by linarith only [small]
  have sq : (39/100)^2 < q.delta^2 := by
    linarith only [q.delta_sq,bound,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 11/26) s 2]
  have gap : 39/100 < q.delta := by nlinarith only [q.delta_pos pu,sq]
  have y : 2/5 < 1/q.otherD := by
    unfold delta at gap
    linarith only [q.column_moments.1,gap,small]
  have x : 1/D < 3/200 := by
    by_contra! low
    nlinarith only [norm,y,low]
  have tr : weight a b o.w o.z D < 11/40 := by nlinarith only [h.norm,x]
  have e := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 5) (by norm_num) large
  have rat : (2 + a*q.u + b*q.v)/(q.f : ℝ) < 5/8 := by nlinarith only [e,h.rational_bound]
  rcases h.joint.second with weak|five
  · linarith only [weak,sq]
  · linarith only [five,gap,q.gamma_eq a b,rat,tr]

theorem small_rows (pu : IsPseudoUnitary C) : q.u = 0 ∨
    ((q.u = 1 ∨ q.u = -1) ∧ (q.v = -q.u ∨ q.v = -2*q.u)) := by
  rcases q.alternatives with z|r|e|b
  · exact .inl z
  · exact .inr r
  · exact (h.not_eleven pu e).elim
  · exact (not_le.mpr (h.below_thirteen pu) b).elim

end TraceBounds
end CatLib.RankFive.InvolutionOrbit.Orbit
