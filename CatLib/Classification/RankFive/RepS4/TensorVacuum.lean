/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 07:04:35 +08:00
-/
module

public import CatLib.Classification.RankFive.RepS4.TensorGauge
import Mathlib.Tactic.LinearCombination

/-! # The dimension-two vacuum coefficient for the S₄ rule

The adjacent dimension-three channels rule out the two nontrivial
associators on the rank-three subring. This calculation uses the
pentagon only, before invoking any braiding.
-/

@[expose] public section
noncomputable section
namespace CatLib.RankFive.RepS4

variable {P : Data}

/-- The two paths through channel 2 force the same coefficient. -/
theorem Fixed.half (p : Fixed P) : P.val 222200 = 1/2 := by
  have k : P.val 122120 = 1 := p (122120,221) (by decide +kernel)
  have l : P.val 112202 = 1 := p (112202,110) (by decide +kernel)
  have m : P.val 223303 = 1 := p (223303,220) (by decide +kernel)
  have n : P.val 223323 = 1 := p (223323,222) (by decide +kernel)
  have h₁ : P.val 222210 * P.val 1 =
      P.val 122120 * P.val 1 * P.val 222200 + 0 := P.sparse 122222102
  have h₂ : P.val 1 * P.val 1 =
      P.val 112202 * P.val 122021 * P.val 122120 + 0 := P.sparse 112200201
  have h₃ : P.val 1 * P.val 223303 =
      P.val 222200 * P.val 1 * P.val 223303 +
        (P.val 222202 * P.val 223323 * P.val 223323 + 0) := P.sparse 222330233
  have h₄ : P.val 0 * P.val 0 =
      P.val 222210 * P.val 1 * P.val 223303 +
        (P.val 222212 * P.val 223323 * P.val 223323 + 0) := P.sparse 222331233
  have h₅ : P.val 222202 * P.val 122222 =
      P.val 122021 * P.val 112202 * P.val 222212 + 0 := P.sparse 122222022
  have h₆ : P.val 222212 * P.val 122222 =
      P.val 122120 * P.val 1 * P.val 222202 + 0 := P.sparse 122222122
  simp only [k,l,m,n,P.val_one,P.val_zero,mul_one,one_mul,zero_mul,add_zero]
    at h₁ h₂ h₃ h₄ h₅ h₆
  rw [← h₂,one_mul] at h₅
  have d : P.val 222202 - P.val 222212 = 1 := by
    linear_combination h₁ - h₃ + h₄
  have z : P.val 122222 = -1 := by
    linear_combination h₅ - h₆ - (P.val 122222 + 1) * d
  rw [z] at h₆
  linear_combination -h₃ - 1/2*d + 1/2*h₆

end CatLib.RankFive.RepS4
