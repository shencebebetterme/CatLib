/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-07 20:45:25 +08:00
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

/-! # Quadratic codegree bounds when both tables have a codegree-two character

Write `E,E'` for the two signed codegrees and `D,D'` for the Perron codegrees.
The remaining rational codegrees `h,H` determine the two reciprocal sums.
-/

@[expose] public section
namespace CatLib.RankFour

/-- A totally positive quadratic integer with norm `k` has larger conjugate
greater than five halves if its smaller conjugate is less than one. -/
theorem norm_conjugate_gt_five_halves {s : ℝ} {k : ℕ} {t : ℤ}
    (pos : 0 < k) (size : (k:ℝ) < s) (tr : s + k/s = t) : 5/2 < s := by
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast pos
  have spos : 0 < s := by linarith
  have eq : s^2 + k = (t:ℝ)*s := by field_simp at tr; nlinarith only [tr]
  have lt : (k:ℝ)+1 < t := by
    by_contra! h
    nlinarith only [eq,mul_pos (by linarith : 0 < s-1) (sub_pos.mpr size),
      mul_le_mul_of_nonneg_right h spos.le]
  have zi : (k:ℤ)+1<t := by exact_mod_cast lt
  have ge : (k:ℝ)+2≤t := by exact_mod_cast (show (k:ℤ)+2≤t by omega)
  by_contra! h
  nlinarith only [eq,mul_nonneg (sub_nonneg.mpr ge) spos.le,
    mul_nonneg (sub_nonneg.mpr k1) (by linarith : 0 ≤ s-1),
    mul_nonpos_of_nonneg_of_nonpos (by linarith : 0 ≤ s-1) (by linarith : s-5/2≤0),h]

/-- Under the strict upper-root comparison the smaller signed reciprocal sum
is strictly less than the ordinary reciprocal sum. -/
theorem fixed_reciprocal_strict {D d E e : ℝ} {k : ℕ} (dp : 0 < d) (ep : 0 < e)
    (order : e ≤ E) (strict : E < D) (kp : 0 < k) (norm : E*e = k*(D*d)) :
    1/E + 1/e < 1/D + 1/d := by
  have Ep : 0 < E := ep.trans_le order
  have Dp : 0 < D := Ep.trans strict
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast kp
  have inv : 1/d = (k:ℝ)*D/(E*e) := by
    apply (eq_div_iff (mul_pos Ep ep).ne').mpr
    rw [norm]; field_simp
  rw [inv]
  field_simp [Ep.ne',ep.ne',Dp.ne']
  nlinarith only [mul_pos (sub_pos.mpr strict) (sub_pos.mpr (order.trans_lt strict)),
    mul_nonneg (sub_nonneg.mpr k1) (sq_nonneg D)]

/-- The second rational signed codegree is three or four. The fixed
invertible supplies the ordinary codegree two, hence its other quadratic
conjugate is greater than two and the norm bound rules out every `h ≥ 6`. -/
theorem fixed_quadratic_short_codegree {D d E e : ℝ} {k : ℕ} {t h H r v : ℤ}
    (dp : 0 < d) (ep : 0 < e) (order : e ≤ E) (strict : E < D) (kp : 0 < k)
    (norm : E*e = k*(D*d)) (tr : E/D + e/d = t)
    (h3 : 3 ≤ h) (H3 : 3 ≤ H) (form : h=2+r^2+v^2)
    (signed : 1/E+1/e = 1/2-1/(h:ℝ)) (ordinary : 1/D+1/d = 1/2-1/(H:ℝ))
    (divisibility : (H:ℝ)^2 ≤ E*e) : h=3 ∨ h=4 := by
  have Ep := ep.trans_le order
  have Dp := Ep.trans strict
  have hp : (0:ℝ)<h := by exact_mod_cast (show 0<h by omega)
  have Hp : (0:ℝ)<H := by exact_mod_cast (show 0<H by omega)
  have small := fixed_reciprocal_strict dp ep order strict kp norm
  rw [signed,ordinary] at small
  have hinv : 1/(H:ℝ) < 1/(h:ℝ) := by linarith only [small]
  have hH : h < H := by
    by_contra! hle
    exact (one_div_le_one_div_of_le Hp (by exact_mod_cast hle)).not_gt hinv
  have size : (k:ℝ)<e/d := by
    apply (lt_div_iff₀ dp).mpr
    by_contra! h
    nlinarith only [norm,mul_pos (mul_pos (by exact_mod_cast kp : (0:ℝ)<k) dp) (sub_pos.mpr strict),
      mul_le_mul_of_nonneg_left h Ep.le]
  have ratio : e/d + k/(e/d) = (t:ℝ) := by
    have eq : (k:ℝ)/(e/d) = E/D := by field_simp; nlinarith only [norm]
    linarith only [eq,tr]
  have scale := norm_conjugate_gt_five_halves kp size ratio
  have d2 : 2<d := by
    have inv : 1/d < 1/2 := by linarith only [ordinary,one_div_pos.mpr Dp,one_div_pos.mpr Hp]
    by_contra! le
    exact (one_div_le_one_div_of_le dp le).not_gt inv
  have e5 : 5<e := by
    have := (lt_div_iff₀ dp).mp scale
    linarith
  have h6 : h < 6 := by
    by_contra! high
    have h6 : (6:ℝ) ≤ h := by exact_mod_cast high
    have q : (1/3:ℝ) ≤ 1/E+1/e := by
      have := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<6) h6
      linarith only [signed,this]
    have e6 : e ≤ 6 := by
      have a := one_div_le_one_div_of_le ep order
      have inv : 1/(6:ℝ) ≤ 1/e := by linarith only [q,a]
      by_contra! lt
      exact (one_div_lt_one_div_of_lt (by norm_num : (0:ℝ)<6) lt).not_ge inv
    have H7 : (7:ℝ) ≤ H := by exact_mod_cast (show 7 ≤ H by omega)
    have large : 49/6 ≤ E := by
      nlinarith only [divisibility,mul_nonneg (sub_nonneg.mpr e6) Ep.le,
        mul_nonneg (sub_nonneg.mpr H7) (by linarith : 0 ≤ (H:ℝ)+7)]
    have x := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<49/6) large
    have y := one_div_lt_one_div_of_lt (by norm_num : (0:ℝ)<5) e5
    linarith only [q,x,y]
  have notFive : h ≠ 5 := by
    intro five
    have smallR : -1 ≤ r ∧ r ≤ 1 := by constructor <;> nlinarith [sq_nonneg v]
    have smallV : -1 ≤ v ∧ v ≤ 1 := by constructor <;> nlinarith [sq_nonneg r]
    obtain ⟨rl,rh⟩ := smallR
    obtain ⟨vl,vh⟩ := smallV
    interval_cases r <;> interval_cases v <;> omega
  omega

end CatLib.RankFour
