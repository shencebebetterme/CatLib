/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 06:15:26 +08:00
-/
module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-! # Joint Fourier bounds for a near group of order four

Write the multiplicity as 4a and put t² = a² + 1. The real parts
of the two nonconstant Fourier coefficients X, Y satisfy
−4tX = a and −4tY ≥ ab − 2, where b counts the self-dual lines.
Squaring the joint bounds directly avoids decimal approximations.
See S. Palcoux, hexagon 2611.00986v3, §7.2, p. 15.
-/

@[expose] public section
namespace CatLib.RankFive.FourInvertibles

private theorem scaled {c : ℕ} {s t k m y : ℝ} (pos : 0 < t)
    (hs : 0 < s) (sc : s ≤ c) (hm : 0 ≤ m) (lo : m ≤ 4*t*y)
    (hi : y ≤ k / Real.sqrt c) : s*m^2 ≤ 16*k^2*t^2 := by
  have pc := hs.trans_le sc
  have h := lo.trans (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 4*t))
  rw [← mul_div_assoc,le_div_iff₀ (Real.sqrt_pos.mpr pc)] at h
  have sq := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow, Real.sq_sqrt pc.le] at sq
  nlinarith only [sq, mul_le_mul_of_nonneg_right sc (sq_nonneg m)]

set_option maxHeartbeats 680000

theorem parameter_bound {a c : ℕ} {b t x y : ℝ}
    (ha : 0 < a) (hb : 2 ≤ b) (pos : 0 < t) (sq : t^2 = (a:ℝ)^2 + 1)
    (first : -(4*t)*x = a) (second : (a:ℝ)*b - 2 ≤ -(4*t)*y)
    (small : c = 5 ∨ 8 ≤ c)
    (odd : Odd c → |y| ≤ 1 / Real.sqrt c)
    (even : Even c → 2*|x| + |y| ≤ 2 / Real.sqrt c)
    (five : c = 5 → |4*x+y| ≤ 3 / Real.sqrt 5)
    (three : a = 3 → 40 ≤ c) (four : a = 4 → 17 ≤ c) :
    a = 1 ∨ a = 2 ∧ b < 4 := by
  by_cases one : a = 1
  · exact Or.inl one
  have h2 : 2 ≤ (a : ℝ) := by exact_mod_cast (show 2 ≤ a by omega)
  by_contra! bad
  have ab : 2*(a:ℝ) - 2 ≤ -(4*t)*y := by nlinarith
  have two (e : a = 2) : 6 ≤ -(4*t)*y := by
    have bb := bad.2 e
    norm_num [e] at second
    linarith
  rcases small with rfl | hc
  · have lo : 6*(a:ℝ) - 2 ≤ 4*t*|4*x+y| := by
      nlinarith only [first,ab,mul_le_mul_of_nonneg_left (neg_le_abs (4*x+y)) pos.le]
    have z := scaled (c := 5) (k := 3) pos (by norm_num : (0:ℝ) < 5) (by norm_num)
      (by linarith : 0 ≤ 6*(a:ℝ) - 2) lo (by norm_num; exact five rfl)
    by_cases e : a = 2
    · have lt : 14 ≤ 4*t*|4*x+y| := by
        nlinarith only [first,two e,h2,mul_le_mul_of_nonneg_left (neg_le_abs (4*x+y)) pos.le]
      have w := scaled (c := 5) (k := 3) pos (by norm_num : (0:ℝ) < 5)
        (by norm_num) (by norm_num) lt (by norm_num; exact five rfl)
      norm_num [e] at sq
      linarith
    have high : 5 ≤ (a : ℝ) := by exact_mod_cast (show 5 ≤ a by omega)
    nlinarith
  have hc8 : (8:ℝ) ≤ c := by exact_mod_cast hc
  rcases Nat.even_or_odd c with ev | od
  · have lo : 4*(a:ℝ) - 2 ≤ 4*t*(2*|x|+|y|) := by
      nlinarith only [first,ab,mul_le_mul_of_nonneg_left (neg_le_abs x) pos.le,
        mul_le_mul_of_nonneg_left (neg_le_abs y) pos.le]
    have z := scaled pos (by norm_num) hc8 (by linarith) lo (even ev)
    by_cases e : a = 2
    · have lt : 10 ≤ 4*t*(2*|x|+|y|) := by
        nlinarith only [first,two e,h2,mul_le_mul_of_nonneg_left (neg_le_abs x) pos.le,
          mul_le_mul_of_nonneg_left (neg_le_abs y) pos.le]
      have w := scaled pos (by norm_num) hc8 (by norm_num) lt (even ev)
      norm_num [e] at sq
      linarith
    have high : 3 ≤ (a : ℝ) := by exact_mod_cast (show 3 ≤ a by omega)
    nlinarith
  · have hc9 : (9:ℝ) ≤ c := by
      obtain ⟨w,hw⟩ := od
      exact_mod_cast (show 9 ≤ c by omega)
    have lo : 2*(a:ℝ) - 2 ≤ 4*t*|y| := by
      nlinarith only [ab,mul_le_mul_of_nonneg_left (neg_le_abs y) pos.le]
    by_cases e : a = 2
    · have lt : 6 ≤ 4*t*|y| := by
        nlinarith only [two e,mul_le_mul_of_nonneg_left (neg_le_abs y) pos.le]
      have w := scaled pos (by norm_num) hc9 (by norm_num) lt (odd od)
      norm_num [e] at sq
      linarith
    by_cases e3 : a = 3
    · have hc40 : (40:ℝ) ≤ c := by exact_mod_cast three e3
      have z := scaled pos (by norm_num) hc40 (by linarith) lo (odd od)
      norm_num [e3] at sq z
      linarith
    have z := scaled pos (by norm_num) hc9 (by linarith) lo (odd od)
    have high : 4 ≤ (a:ℝ) := by exact_mod_cast (show 4 ≤ a by omega)
    nlinarith

end CatLib.RankFive.FourInvertibles
