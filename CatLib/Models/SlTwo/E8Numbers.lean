/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-29 11:38:09 +08:00
-/
module

public import CatLib.Models.SlTwo.RacahProfile
public import CatLib.Models.SlTwo.DynkinDimensions
import Mathlib.Tactic.LinearCombination

/-! # Quantum arithmetic at level twenty-eight

The Perron weight equation for the Dynkin graph reduces all quantum
numbers and factorials to polynomials of degree less than eight.
-/

@[expose] public section
noncomputable section
namespace CatLib.SlTwo.SU2.E8
open Racah
set_option maxHeartbeats 850000
set_option maxRecDepth 4000

local notation "q" => qNumber 28
local notation "f" => qFactorial 28
local notation "x" => qNumber 28 2

theorem polynomial : x^8 - 7*x^6 + 14*x^4 - 8*x^2 + 1 = 0 := by
  rw [qNumber_two_dynkin (by decide)]
  exact RootedGraph.Dynkin.e8

theorem q7 : q 7 = x^6 - 5*x^4 + 6*x^2 - 1 := by
  rw [qNumber_step 28 5, qNumber_six, qNumber_five]
  ring

theorem q8 : q 8 = x^7 - 6*x^5 + 10*x^3 - 4*x := by
  rw [qNumber_step 28 6, q7, qNumber_six]
  ring

theorem q9 : q 9 = x^4 - 2*x^2 := by
  rw [qNumber_step 28 7, q8, q7]
  linear_combination polynomial

theorem q10 : q 10 = -x^7 + 7*x^5 - 12*x^3 + 4*x := by
  rw [qNumber_step 28 8, q9, q8]
  ring

theorem q11 : q 11 = x^4 - 2*x^2 + 1 := by
  rw [qNumber_step 28 9, q10, q9]
  linear_combination (-1) * polynomial

theorem q12 : q 12 = x^7 - 6*x^5 + 10*x^3 - 3*x := by
  rw [qNumber_step 28 10, q11, q10]
  ring

theorem q13 : q 13 = x^6 - 5*x^4 + 7*x^2 - 2 := by
  rw [qNumber_step 28 11, q12, q11]
  linear_combination polynomial

theorem q14 : q 14 = x^5 - 3*x^3 + x := by
  rw [qNumber_step 28 12, q13, q12]
  ring

theorem q15 : q 15 = 2*x^4 - 6*x^2 + 2 := by
  rw [qNumber_step 28 13, q14, q13]
  ring

theorem f1 : f 1 = 1 := by rw [qFactorial_step 28 0, qFactorial_zero, qNumber_one, one_mul]

theorem f2 : f 2 = x := by
  rw [qFactorial_step 28 1, f1]
  ring

theorem f3 : f 3 = x^3 - x := by
  rw [qFactorial_step 28 2, f2, qNumber_three]
  ring

theorem f4 : f 4 = x^6 - 3*x^4 + 2*x^2 := by
  rw [qFactorial_step 28 3, f3, qNumber_four]
  ring

theorem f5 : f 5 = 5*x^6 - 15*x^4 + 9*x^2 - 1 := by
  rw [qFactorial_step 28 4, f4, qNumber_five]
  linear_combination (x^2 + 1) * polynomial

theorem f6 : f 6 = 14*x^7 - 42*x^5 + 26*x^3 - 3*x := by
  rw [qFactorial_step 28 5, f5, qNumber_six]
  linear_combination (5*x^3) * polynomial

theorem f7 : f 7 = 91*x^7 - 277*x^5 + 178*x^3 - 23*x := by
  rw [qFactorial_step 28 6, f6, q7]
  linear_combination (14*x^5 - 14*x^3 + 26*x) * polynomial

theorem f8 : f 8 = 1286*x^6 - 3914*x^4 + 2518*x^2 - 325 := by
  rw [qFactorial_step 28 7, f7, q8]
  linear_combination (91*x^6 - 186*x^4 + 174*x^2 + 325) * polynomial

theorem f9 : f 9 = 9954*x^6 - 30297*x^4 + 19492*x^2 - 2516 := by
  rw [qFactorial_step 28 8, f8, q9]
  linear_combination (1286*x^2 + 2516) * polynomial

theorem f10 : f 10 = 41462*x^7 - 126198*x^5 + 81191*x^3 - 10480*x := by
  rw [qFactorial_step 28 9, f9, q10]
  linear_combination (-9954*x^5 + 30297*x^3 + 416*x) * polynomial

theorem f11 : f 11 = 362365*x^7 - 1102932*x^5 + 709585*x^3 - 91592*x := by
  rw [qFactorial_step 28 10, f10, q11]
  linear_combination (41462*x^3 + 81112*x) * polynomial

theorem f12 : f 12 = 6557864*x^6 - 19960202*x^4 + 12841644*x^2 - 1657577 := by
  rw [qFactorial_step 28 11, f11, q12]
  linear_combination (362365*x^6 - 740567*x^4 + 693748*x^2 + 1657577) * polynomial

theorem f13 : f 13 = 61366625*x^6 - 186781891*x^4 + 120168451*x^2 - 15511134 := by
  rw [qFactorial_step 28 12, f12, q13]
  linear_combination (6557864*x^4 - 6844474*x^2 + 18826288) * polynomial

theorem f14 : f 14 = 293540262*x^7 - 893449904*x^5 + 574812100*x^3 - 74195743*x := by
  rw [qFactorial_step 28 13, f13, q14]
  linear_combination (61366625*x^3 + 58684609*x) * polynomial

theorem f15 : f 15 = 2808232828*x^7 - 8547431734*x^5 + 5499096438*x^3 - 709813774*x := by
  rw [qFactorial_step 28 14, f14, q15]
  linear_combination (587080524*x^3 + 561422288*x) * polynomial

theorem f29 : f 29 =
    71026305974187521970*x^6 - 216183108315664229190*x^4 + 139084089571010065410*x^2 - 17952731623221616680 := by
  rw [← qFactorial_complement 28 14 (by decide), show 28+1-14 = 15 by decide, f14, f15]
  linear_combination (824329400088120936*x^6 + 752275099405123732*x^4 +
    4590428575116432112*x^2 + 17952731623221616680) * polynomial

end CatLib.SlTwo.SU2.E8
