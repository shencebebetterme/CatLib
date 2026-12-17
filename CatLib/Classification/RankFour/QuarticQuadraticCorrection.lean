/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 20:49:23 +08:00
-/
module

public import CatLib.Classification.RankFour.QuarticDimensionBound

/-! # Quadratic conjugates in the quartic correction estimate

When the quotient has degree two in the quartic field, both embeddings
occur twice. Two simple rational bounds prove the required correction
for all 27 quadratic polynomials in the first row of Lemma 9.4 at once.
-/

@[expose] public section
namespace CatLib.RankFour.QuarticBounds

private noncomputable def correction (x : ℝ) : ℝ := (1/3*x+1/2)^2/(x^2+1)

/-- The two roots of the quadratic quotient each occur twice in the
quartic trace. Removing a least root leaves correction strictly below 17/20.
The integral norm is one or two. If it is two, the trace is even. -/
theorem quadratic_conjugate_correction {x y : ℝ} (xp : 0 < x) (small : x ≤ 1)
    (trace : 3 ≤ x+y) (norm : x*y=1 ∨ x*y=2 ∧ 4 ≤ x+y) :
    (1/3*x+1/2)^2/(x^2+1) + 2*((1/3*y+1/2)^2/(y^2+1)) < 17/20 := by
  have ybound : 13/5 ≤ y := by
    rcases norm with h | ⟨_,high⟩
    · have b : 2 ≤ y := by linarith only [small,trace]
      have a : x ≤ 1/2 := by nlinarith only [mul_le_mul_of_nonneg_left b xp.le,h]
      have b' : 5/2 ≤ y := by linarith only [a,trace]
      have a' : x ≤ 2/5 := by nlinarith only [mul_le_mul_of_nonneg_left b' xp.le,h]
      linarith only [trace,a']
    · linarith only [high,small]
  have low : correction x ≤ 13/36 := by
    apply (div_le_iff₀ (by positivity : 0 < x^2+1)).mpr
    nlinarith only [sq_nonneg (3*x-2)]
  have high : correction y ≤ 35/144 := by
    apply (div_le_iff₀ (by positivity : 0 < y^2+1)).mpr
    nlinarith only [sq_nonneg (y-13/5),ybound]
  change correction x+2*correction y < _
  linarith only [low,high]

end CatLib.RankFour.QuarticBounds
