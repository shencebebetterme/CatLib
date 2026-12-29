/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 02:44:47 +08:00
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-!
# A real obstruction to a four-cycle of formal codegrees

For the signed square roots `a,b,c,d` of the four ordinary weights,
the two correlations are determined by the remaining weight `h`. The
Fourier bound controls the two differences of *squares*. We use the
correlations to control the differences of square roots and contradict
the lower bounds on the positive dimensions.
-/

@[expose] public section
namespace CatLib.RankFive.OrdinaryMatrix

private lemma double_min (x y : ℝ) :
    abs (|x + y| - |x - y|) = min (2 * |x|) (2 * |y|) := by
  have prod : |x + y| * |x - y| = |x ^ 2 - y ^ 2| := by
    rw [← abs_mul, show (x + y) * (x - y) = x ^ 2 - y ^ 2 by ring]
  rcases le_total (x^2) (y^2) with h | h
  · rw [min_eq_left (mul_le_mul_of_nonneg_left (sq_le_sq.mp h) (by norm_num : (0:ℝ) ≤ 2))]
    rw [abs_of_nonpos (sub_nonpos.mpr h)] at prod
    have e : (|x + y| - |x - y|)^2 = (2*x)^2 := by
      linear_combination (sq_abs (x + y)) + (sq_abs (x - y)) - 2 * prod
    exact (le_antisymm (sq_le_sq.mp e.le) (sq_le_sq.mp e.ge)).trans (by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)])
  · rw [min_eq_right (mul_le_mul_of_nonneg_left (sq_le_sq.mp h) (by norm_num : (0:ℝ) ≤ 2))]
    rw [abs_of_nonneg (sub_nonneg.mpr h)] at prod
    have e : (|x + y| - |x - y|)^2 = (2*y)^2 := by
      linear_combination (sq_abs (x + y)) + (sq_abs (x - y)) - 2 * prod
    exact (le_antisymm (sq_le_sq.mp e.le) (sq_le_sq.mp e.ge)).trans (by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)])

private lemma energy {A B w v : ℝ} (s : A + B = 1) (q : w^2 + v^2 = 1) :
    A^2*w^2 + B^2*v^2 = (A-B)*w^2 + B^2 := by
  linear_combination (A-B)*w^2*s + B^2*q

private lemma small_difference {A B w v : ℝ} (s : A + B = 1) (q : w^2 + v^2 = 1)
    (bound : A^2*w^2 + B^2*v^2 ≤ 2 / 15) (order : B ≤ A) :
    w < 2 / 5 := by
  rw [energy s q] at bound
  by_contra! hw
  have h : 4/25 ≤ w^2 := by nlinarith
  linarith only [mul_nonneg (sub_nonneg.mpr order) (sub_nonneg.mpr h),
    sq_nonneg (B-4/25), s, bound]

private lemma first_larger {A B w v : ℝ} (s : A + B = 1) (q : w^2 + v^2 = 1)
    (hw : 0 ≤ w) (hv : 0 ≤ v)
    (bound : A^2*w^2 + B^2*v^2 ≤ 2 / 15) (mn : |A-w| < |B-v|) :
    B ≤ A := by
  by_contra! lt
  have vsmall := small_difference (A := B) (B := A) (w := v) (v := w)
    (by linarith) (by linarith) (by linarith) lt.le
  have vw : 1 ≤ v + w := by nlinarith [mul_nonneg hv hw]
  rw [abs_of_nonpos (by linarith : A-w ≤ 0), abs_of_nonneg (by linarith : 0 ≤ B-v)] at mn
  linarith

private lemma large_fixed_integer {A B w h a : ℝ}
    (s : A + B = 1) (p : A * B = h) (order : B ≤ A) (small : w < 2/5)
    (least : |A-w| = 2 * |a|) (lower : (8/5)^2 * a^2 ≤ h)
    (upper : h ≤ 1/8) : False := by
  have big : 17/20 < A := by
    by_contra! ha
    nlinarith only [ha, s, p, upper, order, mul_nonneg
      (show 0 ≤ 17/20-A by linarith) (show 0 ≤ A-1/2 by linarith)]
  rw [abs_of_nonneg (by linarith : 0 ≤ A-w)] at least
  have hlt : 9/40 < |a| := by linarith
  nlinarith only [lower, upper, hlt, sq_abs a]

private lemma small_fixed_integer {A B w v : ℝ}
    (s : A + B = 1) (p : A * B = 1/5) (order : B ≤ A)
    (q : w^2 + v^2 = 1) (hw : 0 ≤ w) (hv : 0 ≤ v)
    (bound : A^2*w^2 + B^2*v^2 ≤ 2 / 15) (gap : 2 * |A-w| ≤ |B-v|) : False := by
  have lower : 723/1000 < A := by
    by_contra! ha
    nlinarith only [ha, s, p, order, mul_nonneg
      (show 0 ≤ 723/1000-A by linarith) (show 0 ≤ A-1/2 by linarith)]
  have upper : A < 724/1000 := by
    by_contra! ha
    nlinarith only [ha, s, p, sq_nonneg (A-724/1000)]
  rw [energy s q] at bound
  have small : w < 36/100 := by
    by_contra! ha
    have ww : (36/100)^2 ≤ w^2 := by nlinarith
    have b : (276/1000)^2 ≤ B^2 := by nlinarith only [upper, s]
    linarith only [mul_le_mul (show 446/1000 ≤ A-B by linarith) ww
      (by norm_num) (by linarith), b, bound]
  have vhigh : B ≤ v := by nlinarith only [q, small, s, lower, hw, hv]
  have vmax : v ≤ 1 := by nlinarith [sq_nonneg w]
  rw [abs_of_nonneg (by linarith : 0 ≤ A-w), abs_of_nonpos (by linarith : B-v ≤ 0)] at gap
  linarith

/-- A four-cycle cannot obey both the Fourier estimate and the
dimension bounds forced by the ordinary character table. The integer
`n` is the diagonal entry in the fixed row. -/
theorem quartic_bounds {a b c d h : ℝ} {n : ℤ} (pos : 0 < h)
    (norm : a^2+b^2+c^2+d^2+h = 1)
    (corr : (a+c)*(b+d) = -h) (opp : 2*a*c + 2*b*d = -h)
    (fixed : h * ((n : ℝ)^2 + 4) = 1)
    (first : a^2 < b^2) (second : a^2 < c^2) (third : a^2 < d^2)
    (lower : (8/5)^2 * a^2 ≤ h)
    (strong : n^2 = 1 → 4*a^2 ≤ b^2 ∧ 4*a^2 ≤ d^2)
    (bound : (a^2-c^2)^2 + (b^2-d^2)^2 ≤ 2 / 15) : False := by
  let A := |a+c|
  let B := |b+d|
  let w := |a-c|
  let v := |b-d|
  have p : A * B = h := by
    rw [show A * B = |(a+c)*(b+d)| from (abs_mul ..).symm, corr, abs_neg, abs_of_pos pos]
  have q : w^2 + v^2 = 1 := by
    dsimp only [w,v]
    rw [sq_abs,sq_abs]
    linarith only [norm,opp]
  have s : A + B = 1 := by
    have u : A^2 + B^2 + 2 * h = 1 := by
      dsimp only [A,B]
      rw [sq_abs,sq_abs]
      linarith only [norm,opp]
    nlinarith only [p,u,show 0 ≤ A+B by positivity]
  have hw : 0 ≤ w := abs_nonneg _
  have hv : 0 ≤ v := abs_nonneg _
  have hb : A^2*w^2 + B^2*v^2 ≤ 2 / 15 := by
    dsimp only [A,B,w,v]
    simp only [sq_abs]
    convert bound using 1
    ring
  have least : |A-w| = 2 * |a| := (double_min a c).trans <|
    min_eq_left (mul_le_mul_of_nonneg_left (sq_lt_sq.mp second).le (by norm_num))
  have other : |B-v| = min (2 * |b|) (2 * |d|) := double_min b d
  have mn : |A-w| < |B-v| := by
    rw [least,other]
    exact lt_min (by linarith only [sq_lt_sq.mp first]) (by linarith only [sq_lt_sq.mp third])
  have order := first_larger s q hw hv hb mn
  by_cases zero : n = 0
  · subst n
    norm_num at fixed
    have ab : A = B := by nlinarith only [p,s,fixed,sq_nonneg (A-B)]
    rw [energy s q,ab] at hb
    nlinarith only [ab,s,hb]
  by_cases one : n^2 = 1
  · have nf : (n:ℝ)^2 = 1 := by exact_mod_cast one
    rw [nf] at fixed
    apply small_fixed_integer s (by linarith) order q hw hv hb
    rw [least,other]
    have step {x : ℝ} (hx : 4*a^2 ≤ x^2) : 2 * (2 * |a|) ≤ 2 * |x| := by
      have hh := sq_le_sq.mp (show (2*a)^2 ≤ x^2 by linarith only [hx])
      rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)] at hh
      exact mul_le_mul_of_nonneg_left hh (by norm_num)
    exact le_min (step (strong one).1) (step (strong one).2)
  have ng : (4:ℤ) ≤ n^2 := by
    have nn : n ≠ -1 := by rintro rfl; norm_num at one
    have np : n ≠ 1 := by rintro rfl; norm_num at one
    rcases (show n ≤ -2 ∨ 2 ≤ n by omega) with u | u <;> nlinarith
  have nreal : (4:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast ng
  exact large_fixed_integer s p order (small_difference s q hb order) least lower
    (by linarith only [fixed,mul_le_mul_of_nonneg_left nreal pos.le])

end CatLib.RankFive.OrdinaryMatrix
