/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 05:06:50 +08:00
-/
module

public import CatLib.Classification.RankFive.Lpr24.Coordinates
import Mathlib.Tactic.LinearCombination

/-!
# The exceptional channels of LPR24

The pentagons on the dimension-two object force the sign and a
half-integer coefficient. After this sign is known, cancellation in
three pentagons forces the vanishing representatives 222222, 242333
and 333322. Support propagation handles every other exceptional entry.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.Lpr24
open FSymbol.Five
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 4096

private def start : Support := ⟨[0,222222,242333,333322],covered⟩

private def zeroSteps : Support.Proof :=
  [(-232334,[(0,213232343)]),(-232343,[(0,231234323)]),(-232433,[(0,232243303)]),
   (-232444,[(0,223230344)]),(-242344,[(0,242234304)]),(-242434,[(0,232244314)]),
   (-242443,[(0,124232334)]),(-323234,[(0,232304442)]),(-323243,[(0,232303432)]),
   (-324233,[(0,232403332)]),(-324244,[(0,232404342)]),(-334422,[(0,233433124)]),
   (-343422,[(0,234333024)]),(-344322,[(0,234434123)]),(-423233,[(0,232324331)]),
   (-423244,[(0,232324440)]),(-424234,[(0,232424340)]),(-424243,[(0,232424431)]),
   (-433422,[(0,133344223)]),(-434322,[(0,233434224)]),(-443322,[(0,234334224)]),
   (-444422,[(0,234444223)])]

private theorem checked : Support.verifies (table .lpr24) start zeroSteps = true := by
  decide +kernel

namespace Fixed
variable {P : Data} (h : Fixed P)
include h

private theorem dimension_two : A P = -1 ∧ P.val 222212 = -1/2 := by
  have p1 : P.val 1 * P.val 112202 =
      P.val 112202 * A P * A P + 0 := P.sparse 112220222
  have p2 : P.val 1 * P.val 223303 =
      P.val 222200 * P.val 1 * P.val 223303 +
      (P.val 222202 * P.val 223323 * P.val 223323 + 0) := P.sparse 222330233
  have p3 : P.val 222210 * P.val 1 =
      P.val 122120 * P.val 1 * P.val 222200 + 0 := P.sparse 122222102
  have p4 : P.val 0 * P.val 0 =
      P.val 222210 * P.val 1 * P.val 223303 +
      (P.val 222212 * P.val 223323 * P.val 223323 + 0) := P.sparse 222331233
  have p5 : P.val 222212 * A P =
      P.val 122120 * P.val 1 * P.val 222202 + 0 := P.sparse 122222122
  have x : P.val 112202 = 1 := h (112202,110) (by decide +kernel)
  have y : P.val 223303 = 1 := h (223303,220) (by decide +kernel)
  have z : P.val 223323 = 1 := h (223323,233) (by decide +kernel)
  have w : P.val 122120 = 1 := h (122120,221) (by decide +kernel)
  simp only [x,y,z,w,Solution.val_one,Solution.val_zero] at p1 p2 p3 p4 p5
  have t : P.val 222212 * (A P - 1) = 1 := by linear_combination p5 + p3 + p4 - p2
  have a : A P = -1 := by linear_combination -(A P + 1) * t - P.val 222212 * p1
  rw [a] at t
  exact ⟨a,by linear_combination -t / 2⟩

theorem A_eq : A P = -1 := h.dimension_two.1

theorem C_eq : C P = -1/2 := by
  have e := h.entry 222212 (2,0,1,0,0,0,0,0,0) (by decide +kernel)
  rw [h.dimension_two.2] at e
  simpa [monomial,h.A_eq] using e.symm

private theorem zero_222222 : P.val 222222 = 0 := by
  have p : P.val 222222 * A P =
      A P * A P * P.val 222222 + 0 := P.sparse 122222222
  norm_num [monomial,h.A_eq] at p
  linear_combination (-1/2)*p

private theorem zero_242333 : P.val 242333 = 0 := by
  have p : P.val 242333 * P.val 333323 =
      K P * P.val 332333 * P.val 342333 +
      (P.val 334324 * P.val 342333 * P.val 342343 + 0) := P.sparse 334232333
  rw [h.entry 332333 (0,0,1,0,0,0,0,0,0) (by decide +kernel),
    h.entry 333323 (0,0,0,0,0,0,0,0,0) (by decide +kernel),
    h.entry 334324 (-1,0,0,0,0,0,0,0,1) (by decide +kernel),
    h.entry 342333 (0,0,1,0,0,0,0,0,-1) (by decide +kernel),
    h.entry 342343 (0,0,1,0,0,0,0,0,0) (by decide +kernel)] at p
  norm_num [monomial,h.A_eq] at p
  linear_combination p

private theorem zero_333322 : P.val 333322 = 0 := by
  have p : P.val 243333 * P.val 333322 =
      K P * D P * P.val 343233 +
      (P.val 334324 * P.val 343332 * P.val 343243 + 0) := P.sparse 334332332
  rw [h.entry 243333 (-2,0,0,0,0,0,0,0,0) (by decide +kernel),
    h.entry 334324 (-1,0,0,0,0,0,0,0,1) (by decide +kernel),
    h.entry 343233 (0,0,1,0,0,0,0,0,0) (by decide +kernel),
    h.entry 343243 (-3,0,0,0,0,0,0,0,0) (by decide +kernel),
    h.entry 343332 (1,0,1,1,0,0,0,0,0) (by decide +kernel)] at p
  norm_num [monomial,h.A_eq] at p
  linear_combination p

theorem vanish (i : ℕ) (hi : exceptional.contains i = true) : P.val i = 0 := by
  have hs : start.Holds P :=
    ⟨by simp [start,h.zero_222222,h.zero_242333,h.zero_333322],h.covered_ne⟩
  have he : ∀ j ∈ exceptional, (start.extendBy zeroSteps).zeros.contains j = true := by
    decide +kernel
  exact (hs.deduce checked).1 i
    (List.contains_iff_mem.mp (he i (List.contains_iff_mem.mp hi)))

end Fixed
end CatLib.RankFive.Lpr24
