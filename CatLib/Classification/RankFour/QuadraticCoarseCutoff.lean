/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 22:49:47 +08:00
-/
module

public import CatLib.Classification.RankFour.QuadraticChart

/-! # A coarse cutoff in the quadratic unit-norm branch

Four rational endpoints in the dimension quotient bound the dimension and
the integral trace when the signed complementary norm is at least 100.
-/

@[expose] public section
namespace CatLib.RankFour.QuadraticCoarseCutoff

private theorem endpoint {E t b Z : ℝ} (ht : 0 ≤ t) (tb : t ≤ b) (hb : b ≤ 1/2)
    (budget : (1-2*t)/(3+4*t^2)-11/500 ≤ (3+Real.sqrt (3*(E-1)))/E)
    (z2 : 2 ≤ Z)
    (pos : 3 < Z*((1-2*b)/(3+4*b^2)-11/500))
    (tested : 3*(Z-1) < (Z*((1-2*b)/(3+4*b^2)-11/500)-3)^2) : E < Z := by
  by_contra! ge
  have lo := decreasing_quotient ht tb hb
  have rhs := QuadraticChart.decreasing_radical z2 ge
  have zpos : 0 < Z := by linarith only [z2]
  have bound := (le_div_iff₀ zpos).mp (show
      (1-2*b)/(3+4*b^2)-11/500 ≤ (3+Real.sqrt (3*(Z-1)))/Z by
    linarith only [lo,budget,rhs])
  have radical := (Real.sqrt_lt' (by linarith only [pos])).mpr tested
  linarith only [bound,radical,mul_comm Z ((1-2*b)/(3+4*b^2)-11/500)]

/-- Under the unaveraged moment comparison, the ordinary dimension is less
than 8000 and the trace of the unit-norm ratio is less than 54. -/
theorem dimension_trace_lt (D E t p N : ℝ) (large : 1000 ≤ D)
    (ht : 0 < t) (cap : t < 2/5) (ratio : t*D=E) (order : D ≤ E^2)
    (prod : D < N)
    (moment : p^2+(1-p)^2/2+pairMoment (t*p)-1-1/50-2/N ≤
      (3+Real.sqrt (3*(E-1)))/E) : D<8000 ∧ t+1/t<54 := by
  have dp : 0 < D := by linarith only [large]
  have ep : 0 < E := ratio ▸ mul_pos ht dp
  have err : 2/N ≤ 2/1000 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (large.trans prod.le)
  have budget : (1-2*t)/(3+4*t^2)-11/500 ≤ (3+Real.sqrt (3*(E-1)))/E := by
    linarith only [square_lower t p,err,moment]
  have inv : 1/t ≤ E := by
    apply (div_le_iff₀ ht).mpr
    apply (mul_le_mul_iff_right₀ ep).mp
    nlinarith only [mul_le_mul_of_nonneg_left order ht.le,ratio]
  by_cases a : t ≤ 1/50
  · have ee : E<53 := endpoint ht.le a (by norm_num) budget (by norm_num) (by norm_num) (by norm_num)
    exact ⟨by nlinarith only [order,sq_lt_sq₀ ep.le (by norm_num : (0:ℝ)≤53) |>.mpr ee],
      by linarith only [inv,ee,cap]⟩
  have small : 1/t ≤ 50 := (div_le_iff₀ ht).mpr (by linarith only [lt_of_not_ge a])
  refine ⟨?_, by linarith only [small,cap]⟩
  by_cases b : t ≤ 1/5
  · have ee : E<141 := endpoint ht.le b (by norm_num) budget (by norm_num) (by norm_num) (by norm_num)
    nlinarith only [mul_lt_mul_of_pos_right (lt_of_not_ge a) dp,ee,ratio]
  by_cases c : t ≤ 3/8
  · have ee : E<1420 := endpoint ht.le c (by norm_num) budget (by norm_num) (by norm_num) (by norm_num)
    nlinarith only [mul_lt_mul_of_pos_right (lt_of_not_ge b) dp,ee,ratio]
  have ee : E<2950 := endpoint ht.le cap.le (by norm_num) budget (by norm_num) (by norm_num) (by norm_num)
  nlinarith only [mul_lt_mul_of_pos_right (lt_of_not_ge c) dp,ee,ratio]

end CatLib.RankFour.QuadraticCoarseCutoff
