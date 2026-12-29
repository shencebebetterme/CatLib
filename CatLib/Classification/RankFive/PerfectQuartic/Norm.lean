/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:53:15 +08:00
-/
module

public import CatLib.Classification.RankFive.PerfectQuartic.Search
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A norm bound from three ordinary contrasts and a joint estimate

The joint estimate keeps the smallest reciprocal codegree away from zero.
Each of the other three is bounded below by an ordinary Fourier estimate.
Their sum then controls their product without any discriminant bounds.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.PerfectQuartic

variable {x y z w s Q u a : ℝ}

private theorem product_estimate (pu : 0 < u) (lu : u ≤ 1/800) (lo : u ≤ x)
    (hi : x ≤ 1/17) (pa : 3/20 ≤ a)
    (ly : a-x ≤ y) (lz : a-x ≤ z) (lw : a-x ≤ w)
    (total : 2*a + 56/125 ≤ x+y+z+w) :
    u*(a-u)^2*(56/125) ≤ x*y*z*w := by
  have px := pu.trans_le lo
  have p : 0 ≤ a-x := by linarith
  have diff : 0 ≤ (a-x-u)^2 - x*u := by
    have h := mul_le_mul hi lu pu.le (by norm_num)
    have r : 2/25 ≤ a-x-u := by linarith
    linarith only [h, pow_le_pow_left₀ (by norm_num) r 2]
  have step : u*(a-u)^2 ≤ x*(a-x)^2 := by
    linarith only [mul_nonneg (sub_nonneg.mpr lo) diff]
  have rest : (a-x)^2*(56/125) ≤ y*z*w := by
    have mass : 56/125 ≤ y+z+w-2*(a-x) := by linarith
    apply (mul_le_mul_of_nonneg_left mass (sq_nonneg _)).trans
    have ly' := sub_nonneg.mpr ly
    have lz' := sub_nonneg.mpr lz
    have lw' := sub_nonneg.mpr lw
    linarith only [mul_nonneg (mul_nonneg ly' lz') (p.trans lw),
      mul_nonneg (mul_nonneg p ly') lw', mul_nonneg (mul_nonneg p lz') lw']
  apply (mul_le_mul_of_nonneg_right step (by norm_num : (0 : ℝ) ≤ 56/125)).trans
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left rest px.le

private theorem contrast_lower (h : 5*(2*(x+y)-s)^2 ≤ 1) : s-56/125 ≤ 2*(x+y) := by
  nlinarith only [h, sq_nonneg (2*(x+y)-s+56/125)]

private theorem from_joint {b N : ℝ}
    (hy : 5*(2*(x+y)-s)^2 ≤ 1) (hz : 5*(2*(x+z)-s)^2 ≤ 1)
    (hw : 5*(2*(x+w)-s)^2 ≤ 1) (sum : x+y+z+w = s)
    (hi : x ≤ 1/17) (joint : 2*s + Q ≤ 11/5 + 12*x + 8*Real.sqrt x)
    (pu : 0 < u) (lu : u ≤ 1/800) (bsq : u ≤ b^2) (pb : 0 ≤ b)
    (gap : 11/5 + 12*u + 8*b < 2*s + Q)
    (pa : 3/20 ≤ a) (sa : 2*a + 56/125 ≤ s)
    (n : 0 < N) (lower : 1 ≤ N*(u*(a-u)^2*(56/125))) :
    1 ≤ N*(x*y*z*w) := by
  have lo : u ≤ x := by
    by_contra! lt
    have root := Real.sqrt_le_iff.mpr ⟨pb, lt.le.trans bsq⟩
    linarith only [root, lt, gap, joint]
  apply lower.trans
  apply mul_le_mul_of_nonneg_left _ n.le
  apply product_estimate pu lu lo hi pa
  · linarith only [contrast_lower hy, sa]
  · linarith only [contrast_lower hz, sa]
  · linarith only [contrast_lower hw, sa]
  · exact sa.trans_eq sum.symm

/-- The reciprocal of the norm is bounded below purely in terms of the
trace estimates. For `f=4,5` the parity constraint sharpens the estimate. -/
theorem norm_lower {f : ℕ} (four : 4 ≤ f)
    (hy : 5*(2*(x+y)-s)^2 ≤ 1) (hz : 5*(2*(x+z)-s)^2 ≤ 1)
    (hw : 5*(2*(x+w)-s)^2 ≤ 1) (sum : x+y+z+w = s)
    (hi : x ≤ 1/17) (mass : s = 1 - (f : ℝ)⁻¹)
    (joint : 2*s + Q ≤ 11/5 + 12*x + 8*Real.sqrt x)
    (q4 : f = 4 → 1 ≤ Q) (q5 : f = 5 → 4/5 ≤ Q) (q : 2*s-1 ≤ Q) :
    1 ≤ (Search.cap f : ℝ)*(x*y*z*w) := by
  rcases (show f = 4 ∨ f = 5 ∨ 6 ≤ f by omega) with rfl | rfl | big
  · have h := q4 rfl
    norm_num at mass
    apply from_joint (u := 1/800) (a := (3/4-56/125)/2) (b := 71/2000)
      hy hz hw sum hi joint <;> norm_num [Search.cap] <;> linarith
  · have h := q5 rfl
    norm_num at mass
    apply from_joint (u := 1/1750) (a := (4/5-56/125)/2) (b := 3/125)
      hy hz hw sum hi joint <;> norm_num [Search.cap] <;> linarith
  · have sf : (6 : ℝ) ≤ f := by exact_mod_cast big
    have h := one_div_le_one_div_of_le (by norm_num) sf
    rw [one_div] at h
    have ne : f ≠ 4 := by omega
    apply from_joint (u := 1/3800) (a := (5/6-56/125)/2) (b := 13/800)
      hy hz hw sum hi joint <;> norm_num [Search.cap, ne] <;> linarith

end CatLib.RankFive.PerfectQuartic
