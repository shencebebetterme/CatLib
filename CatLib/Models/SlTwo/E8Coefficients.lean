/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 11:40:43 +08:00
-/
module

public import CatLib.Models.SlTwo.E8Numbers
import Mathlib.Tactic.LinearCombination

/-! # The three interior Racah amplitudes of E₈

After translating and ordering the four lower and upper limits, only
one six-term and two two-term sums remain. The ratio of successive
unsigned summands is a quotient of products of quantum integers.
The displayed polynomial multiples certify each reduction exactly
modulo the degree-eight relation for the fundamental dimension.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.SU2.E8
open Racah
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
local notation "q" => qNumber 28
local notation "f" => qFactorial 28
local notation "x" => qNumber 28 2

private theorem advance {N X Y u v a b : ℝ}
    (h : N * (1 / X) = a) (hx : X ≠ 0) (hy : Y ≠ 0) (hv : v ≠ 0)
    (e : X * v = Y * u) (r : a * u = b * v) :
    N * (1 / Y) = b := by
  have s : N = a * X := (div_eq_iff hx).mp (by simpa [div_eq_mul_inv] using h)
  rw [s, ← mul_div_assoc, mul_one, div_eq_iff hy]
  apply mul_right_cancel₀ hv
  rw [mul_assoc a X v, e]
  linear_combination Y * r

private theorem ten_sum : balanced 28 [0,0,0,0] [5,5,5,13] =
    1 / (f 5^3 * f 13) - 1 / (f 4^3 * f 12) + 1 / (f 2^4 * f 3^3 * f 11) -
      1 / (f 2^3 * f 3^4 * f 10) + 1 / (f 4^4 * f 9) - 1 / (f 5^4 * f 8) := by
  rw [balanced_eq_sum_of_bounds _ _ _ 5 (by decide) (by decide),
    show Finset.Icc (0:ℤ) 5 = {0,1,2,3,4,5} by decide]
  norm_num [Finset.sum_insert, invFact, f1, qFactorial_zero]
  ring

theorem ten : q 11 * amplitude 28 [0,0,0,0] [5,5,5,13] =
    -x^6/3 + 2*x^4 - 7*x^2/3 - 11/6 := by
  have p2 := qFactorial_pos 28 2 (by decide)
  have p3 := qFactorial_pos 28 3 (by decide)
  have p4 := qFactorial_pos 28 4 (by decide)
  have p5 := qFactorial_pos 28 5 (by decide)
  have p8 := qFactorial_pos 28 8 (by decide)
  have p9 := qFactorial_pos 28 9 (by decide)
  have p10 := qFactorial_pos 28 10 (by decide)
  have p11 := qFactorial_pos 28 11 (by decide)
  have p12 := qFactorial_pos 28 12 (by decide)
  have p13 := qFactorial_pos 28 13 (by decide)
  have p29 := qFactorial_pos 28 29 (by decide)
  have vol : distanceProduct 28 [0,0,0,0] [5,5,5,13] = (f 5^6 * f 13^2)^2 := by
    norm_num [distanceProduct, fac, f1]
    ring
  let N := q 11 * (f 5^6 * f 13^2) / f 29
  have t0 : N * (1 / (f 5^3 * f 13)) = 88*x^6/15 - 599*x^4/15 + 2251*x^2/30 - 351/10 := by
    have e : q 11 * (f 5^3 * f 13) = (88*x^6/15 - 599*x^4/15 + 2251*x^2/30 - 351/10) * f 29 := by
      rw [q11, f29, f5, f13]
      linear_combination (7670828125*x^20 - 54031048875*x^18 + 180517786250*x^16 - 312175151675*x^14 +
      408954829300*x^12 - 73931822640*x^10 + 841190915230*x^8 + 2837925714131*x^6 -
      416687650355193767142*x^4 + 1187777800270439401438*x^2 - 630140879975063234334) * polynomial
    unfold N
    rw [← mul_div_assoc, mul_one, div_eq_iff (by positivity), div_eq_iff (by positivity)]
    linear_combination (f 5^3 * f 13) * e
  have t1 : N * (1 / (f 4^3 * f 12)) = -7*x^6/10 + 29*x^4/6 - 139*x^2/15 + 131/30 := by
    apply advance (u := q 5^3 * q 13) (v := 1) t0 (by positivity) (by positivity) (by positivity)
    · rw [qFactorial_step 28 12, qFactorial_step 28 4]
      ring
    · rw [qNumber_five, q13]
      linear_combination (88*x^16/15 - 81*x^14 + 13981*x^12/30 - 21634*x^10/15 + 12931*x^8/5 - 40546*x^6/15 +
      23834*x^4/15 - 14749*x^2/30 + 395/6) * polynomial
  have t2 : N * (1 / (f 2^4 * f 3^3 * f 11)) = -209*x^6/30 + 713*x^4/15 - 1334*x^2/15 + 198/5 := by
    have q2pos := qNumber_pos 28 2 (by decide) (by decide)
    apply advance (u := q 4^3 * q 12) (v := q 2^4) t1 (by positivity) (by positivity) (by positivity)
    · rw [qFactorial_step 28 11, qFactorial_step 28 3, qFactorial_step 28 1]
      rw [f1]
      ring
    · rw [qNumber_four, q12]
      linear_combination (-7*x^14/10 + 25*x^12/3 - 596*x^10/15 + 478*x^8/5 - 592*x^6/5 +
      326*x^4/5) * polynomial
  have t3 : N * (1 / (f 2^3 * f 3^4 * f 10)) = 86*x^6/15 - 584*x^4/15 + 364*x^2/5 - 979/30 := by
    have q3pos := qNumber_pos 28 3 (by decide) (by decide)
    apply advance (u := q 3^3 * q 11) (v := q 3^4) t2 (by positivity) (by positivity) (by positivity)
    · rw [qFactorial_step 28 10, qFactorial_step 28 2]
      ring
    · rw [qNumber_three, q11]
      linear_combination (-209*x^8/30 + 418*x^6/15 - 209*x^4/5 + 418*x^2/15 - 209/30) * polynomial
  have t4 : N * (1 / (f 4^4 * f 9)) = 11*x^6/10 - 37*x^4/5 + 137*x^2/10 - 31/5 := by
    have q4pos := qNumber_pos 28 4 (by decide) (by decide)
    apply advance (u := q 2^3 * q 10) (v := q 4^4) t3 (by positivity) (by positivity) (by positivity)
    · rw [qFactorial_step 28 9, qFactorial_step 28 3, qFactorial_step 28 1]
      rw [f1]
      ring
    · rw [qNumber_four, q10]
      linear_combination (-11*x^10/10 + 83*x^8/30 + 218*x^6/15 - 94*x^4/3) * polynomial
  have t5 : N * (1 / (f 5^4 * f 8)) = -47*x^6/10 + 323*x^4/10 - 307*x^2/5 + 142/5 := by
    have q5pos := qNumber_pos 28 5 (by decide) (by decide)
    apply advance (u := q 9) (v := q 5^4) t4 (by positivity) (by positivity) (by positivity)
    · rw [qFactorial_step 28 8, qFactorial_step 28 4]
      ring
    · rw [qNumber_five, q9]
      linear_combination (47*x^14/10 - 279*x^12/5 + 1326*x^10/5 - 3201*x^8/5 + 4122*x^6/5 - 5531*x^4/10 +
      937*x^2/5 - 142/5) * polynomial
  rw [amplitude, vol, Real.sqrt_sq (by positivity), ← mul_assoc, ← mul_div_assoc, ten_sum]
  change N * _ = _
  simp only [mul_add, mul_sub, t0, t1, t2, t3, t4, t5]
  ring

private theorem mixed_sum : balanced 28 [0,0,4,4] [1,5,5,9] =
    1 / (f 4^2 * f 5^2 * f 9) - 1 / (f 4^2 * f 5^2 * f 8) := by
  rw [balanced_eq_sum_of_bounds _ _ _ 1 (by decide) (by decide),
    show Finset.Icc (0:ℤ) 1 = {0,1} by decide]
  norm_num [Finset.sum_insert, invFact, f1, qFactorial_zero]
  ring

theorem mixed : q 11 * amplitude 28 [0,0,4,4] [1,5,5,9] =
    -1/2 := by
  have p4 := qFactorial_pos 28 4 (by decide)
  have p5 := qFactorial_pos 28 5 (by decide)
  have p8 := qFactorial_pos 28 8 (by decide)
  have p9 := qFactorial_pos 28 9 (by decide)
  have p13 := qFactorial_pos 28 13 (by decide)
  have p29 := qFactorial_pos 28 29 (by decide)
  have vol : distanceProduct 28 [0,0,4,4] [1,5,5,9] = (f 5^3 * f 9^3 * f 13)^2 := by
    norm_num [distanceProduct, fac, f1]
    ring
  let N := q 11 * (f 5^3 * f 9^3 * f 13) / f 29
  have t0 : N * (1 / (f 4^2 * f 5^2 * f 9)) = x^6/6 - 5*x^4/6 + 5*x^2/6 - 1/2 := by
    have e : q 11 * (f 5 * f 9^2 * f 13) = (x^6/6 - 5*x^4/6 + 5*x^2/6 - 1/2) * f 29 * (f 4^2) := by
      rw [q11, f29, f4, f5, f9, f13]
      linear_combination (30401675283892500*x^20 - 216797594815214280*x^18 - 11101851864816215270*x^16 +
      82076048023483568676*x^14 - 236589581868009937476*x^12 + 358821417652171372400*x^10 -
      315463690152460652130*x^8 + 158324315376758315708*x^6 - 35877782781542630368*x^4 -
      2576655501570064*x^2 + 98189449070304) * polynomial
    unfold N
    rw [← mul_div_assoc, mul_one, div_eq_iff (by positivity), div_eq_iff (by positivity)]
    linear_combination (f 5^2 * f 9) * e
  have t1 : N * (1 / (f 4^2 * f 5^2 * f 8)) = x^6/6 - 5*x^4/6 + 5*x^2/6 := by
    have q5pos := qNumber_pos 28 5 (by decide) (by decide)
    apply advance (u := q 5^2 * q 9) (v := q 5^2) t0 (by positivity) (by positivity) (by positivity)
    · rw [qFactorial_step 28 8, qFactorial_step 28 4]
      ring
    · rw [qNumber_five, q9]
      linear_combination (x^10/6 - x^8 + 11*x^6/6 - x^4 + x^2/6) * polynomial
  rw [amplitude, vol, Real.sqrt_sq (by positivity), ← mul_assoc, ← mul_div_assoc, mixed_sum]
  change N * _ = _
  simp only [mul_sub, t0, t1]
  ring

private theorem eighteen_sum : balanced 28 [0,0,0,0] [1,9,9,9] =
    1 / (f 9^3) - 1 / (f 8^3) := by
  rw [balanced_eq_sum_of_bounds _ _ _ 1 (by decide) (by decide),
    show Finset.Icc (0:ℤ) 1 = {0,1} by decide]
  norm_num [Finset.sum_insert, invFact, f1, qFactorial_zero]
  ring

theorem eighteen : q 11 * amplitude 28 [0,0,0,0] [1,9,9,9] =
    -3*x^6/5 + 22*x^4/5 - 41*x^2/5 + 7/10 := by
  have p8 := qFactorial_pos 28 8 (by decide)
  have p9 := qFactorial_pos 28 9 (by decide)
  have p29 := qFactorial_pos 28 29 (by decide)
  have vol : distanceProduct 28 [0,0,0,0] [1,9,9,9] = (f 9^6)^2 := by
    norm_num [distanceProduct, fac, f1]
    ring
  let N := q 11 * (f 9^6) / f 29
  have t0 : N * (1 / (f 9^3)) = -x^6/15 + 11*x^4/10 - 33*x^2/10 - 1/30 := by
    have e : q 11 * (f 9^3) = (-x^6/15 + 11*x^4/10 - 33*x^2/10 - 1/30) * f 29 := by
      rw [q11, f29, f9]
      linear_combination (986263382664*x^14 - 4074355692036*x^12 + 9873932144202*x^10 - 5193755052291*x^8 +
      22261349146491*x^6 + 4735151306967646460*x^4 - 59395272862516925365*x^2 -
      598424403367644652) * polynomial
    unfold N
    rw [← mul_div_assoc, mul_one, div_eq_iff (by positivity), div_eq_iff (by positivity)]
    linear_combination (f 9^3) * e
  have t1 : N * (1 / (f 8^3)) = 8*x^6/15 - 33*x^4/10 + 49*x^2/10 - 11/15 := by
    apply advance (u := q 9^3) (v := 1) t0 (by positivity) (by positivity) (by positivity)
    · rw [qFactorial_step 28 8]
      ring
    · rw [q9]
      linear_combination (-x^10/15 + 31*x^8/30 - 38*x^6/15 + 23*x^4/30 + 29*x^2/30 + 11/15) * polynomial
  rw [amplitude, vol, Real.sqrt_sq (by positivity), ← mul_assoc, ← mul_div_assoc, eighteen_sum]
  change N * _ = _
  simp only [mul_sub, t0, t1]
  ring

end CatLib.SlTwo.SU2.E8
