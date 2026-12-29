/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 18:35:54 +08:00
-/
module

public import CatLib.Models.SlTwo.RacahProfile
public import CatLib.Models.SlTwo.DynkinDimensions
import Mathlib.Tactic.LinearCombination

/-! # The central recoupling coefficient at level sixteen

For the six labels of weight eight all lower bounds are equal,
as are all upper bounds. The alternating sum thus has five terms.
Reducing the resulting expression by the cubic for the square of
the fundamental dimension gives the central entry.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo
open Racah
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

namespace SU2.E7
local notation "q" => qNumber 16
local notation "f" => qFactorial 16

theorem polynomial : (q 2)^6 - 6*(q 2)^4 + 9*(q 2)^2 - 3 = 0 := by
  rw [qNumber_two_dynkin (by decide)]
  exact RootedGraph.Dynkin.e7

theorem q7 : q 7 = (q 2)^4 - 3*(q 2)^2 + 2 := by
  rw [qNumber_step 16 5,qNumber_five,qNumber_six]
  linear_combination polynomial

theorem q8 : q 8 = (q 2)^3 - q 2 := by
  rw [qNumber_step 16 6,qNumber_six,q7]; ring

theorem q9 : q 9 = 2*(q 2)^2 - 2 := by
  rw [qNumber_step 16 7,q7,q8]; ring

theorem d_ne : q 9 - 2 ≠ 0 := by
  intro h
  rw [q9] at h
  have a : (q 2)^2 = 2 := by linarith
  have e := polynomial
  rw [show (q 2)^6 = ((q 2)^2)^3 by ring,show (q 2)^4 = ((q 2)^2)^2 by ring,a] at e
  norm_num at e

theorem central_sum : balanced 16 [0,0,0,0] [4,4,4,4] =
    2 / f 4 ^ 4 - 2 / f 3 ^ 4 + 1 / f 2 ^ 8 := by
  rw [balanced_eq_sum_of_bounds _ _ _ 4 (by decide) (by decide),
    show Finset.Icc (0:ℤ) 4 = {0,1,2,3,4} by decide]
  norm_num [Finset.sum_insert,invFact,qFactorial_step 16 0]
  ring

private theorem simplify_sum :
    f 4 ^ 4 * balanced 16 [0,0,0,0] [4,4,4,4] =
      2 - 2*(q 4)^4 + ((q 3)*((q 2)^2-2))^4 := by
  have u := qNumber_pos 16 2 (by decide) (by decide)
  have v := qNumber_pos 16 3 (by decide) (by decide)
  have w := qNumber_pos 16 4 (by decide) (by decide)
  have e : q 4 = q 2 * ((q 2)^2-2) := by rw [qNumber_four]; ring
  have t : (q 2)^2-2 ≠ 0 := right_ne_zero_of_mul (e ▸ w.ne' : q 2 * ((q 2)^2-2) ≠ 0)
  rw [central_sum,qFactorial_step 16 3,qFactorial_step 16 2,qFactorial_step 16 1,
    qFactorial_step 16 0,qNumber_one,qFactorial_zero,e]
  field_simp

private theorem evaluate :
    (f 4)^2 * (2 - 2*(q 4)^4 + ((q 3)*((q 2)^2-2))^4) * (q 9 - 2) =
      (q 5 * q 6 * q 7 * q 8)^2 * (q 9 - 4) := by
  rw [qFactorial_step 16 3,qFactorial_step 16 2,qFactorial_step 16 1,qFactorial_step 16 0,
      qNumber_one,qFactorial_zero,qNumber_three,qNumber_four,qNumber_five,qNumber_six,q7,q8,q9]
  let x := q 2
  linear_combination (-2*x^28+38*x^26-322*x^24+1606*x^22-5240*x^20+11754*x^18-
    18524*x^16+20546*x^14-15726*x^12+7872*x^10-2258*x^8+232*x^6+24*x^4) * polynomial

theorem central : q 9 * amplitude 16 [0,0,0,0] [4,4,4,4] = (q 9 - 4) / (q 9 - 2) := by
  have vol : distanceProduct 16 [0,0,0,0] [4,4,4,4] = (f 4 ^ 8)^2 := by
    norm_num [distanceProduct,fac]
    ring
  have den : f 17 = (f 4)^2 * (q 5 * q 6 * q 7 * q 8)^2 * q 9 := by
    rw [← qFactorial_complement 16 8 (by decide), show 16+1-8 = 9 by decide,
      qFactorial_step 16 8,qFactorial_step 16 7,qFactorial_step 16 6,qFactorial_step 16 5,
      qFactorial_step 16 4]
    ring
  have a := qFactorial_pos 16 17 (by decide)
  rw [amplitude,vol,Real.sqrt_sq (by positivity),eq_div_iff d_ne,div_mul_eq_mul_div,
    ← mul_div_assoc,div_mul_eq_mul_div,div_eq_iff a.ne',den]
  linear_combination (q 9 * (f 4)^4 * (q 9-2)) * simplify_sum + (q 9 * (f 4)^2) * evaluate

end SU2.E7
end CatLib.SlTwo
