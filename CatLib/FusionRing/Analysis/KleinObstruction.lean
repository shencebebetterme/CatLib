/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 23:25:17 +08:00
-/
module

public import CatLib.FusionRing.Analysis.CosetScale
public import CatLib.FusionRing.Analysis.YoungExamples

/-! # The role of weights in the shift theorems

Liu–Palcoux–Wu, Lemmas 6.7 and 6.9, Theorem 6.12, Proposition 6.13
and Question 6.15. We use the same two-point coset in the Klein four
group throughout. With just the weight of its difference increased,
the Fourier endpoint is still one and the coset is an extremal
projection, but no biprojection has this coset as a right shift.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionBialgebra.Klein
open FiniteGroup
open scoped Classical CatLib.FusionBialgebra.FiniteGroup
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

def assign (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : (fusion G).Weights where
  value i := if i = left then a else if i = right then b else if i = left*right then c else 1
  pos _ := by split_ifs <;> first | assumption | exact zero_lt_one
  dual i := by
    rw [show (fusion G).dual i = i from show i⁻¹ = i by revert i; decide]
  unit := rfl

local notation "d" => left * right
local notation "x" => coset (left * right) left

def heavyDifference := assign 1 1 2 zero_lt_one zero_lt_one (by norm_num)

local notation "P" => heavyDifference.bialgebra

/-- Negative answer to Question 6.15 for Definition 2.13,
even when the uncertainty product is bounded below by one. -/
theorem minimizer_not_bishift :
    (P).transform.Bound 1 ∧ (P).Minimizer x ∧
      (P).transform.Extremal x ∧ IsStarProjection x ∧
      (¬ ∃ b, (P).RightShift b x) ∧ ¬ ∃ b, (P).Bishift b x :=
  coset_obstruction heavyDifference (by
    intro k
    unfold heavyDifference assign
    dsimp
    split_ifs <;> norm_num) (i := d) (j := left) (by decide) (by decide) rfl rfl
    (by change (2:ℝ) ≠ 1; norm_num)

def unequal := assign (1/5) (7/5) 1 (by norm_num) (by norm_num) zero_lt_one

theorem support_not_partial :
    unequal.bialgebra.Minimizer (scaledCoset unequal d left) ∧
      ¬ MultipleOfPartial (scaledCoset unequal d left) :=
  scaled_extremal_fails unequal (by decide) (by decide)
    (by change (1/5:ℝ)^2 + (7/5:ℝ)^2 = 2; norm_num)
    (by change (1/5:ℝ) ≠ 7/5; norm_num)

def halfMass := assign (Real.sqrt (1/2)) (Real.sqrt (1/2)) 1
  (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_pos.mpr (by norm_num)) zero_lt_one

local notation "Q" => halfMass.bialgebra

theorem shift_not_minimizer :
    (Q).RightShift (point 1) x ∧ (Q).Bishift (point 1) x ∧
      (Q).size x * (Q).trace_positive.size ((Q).fourier x) = 1/2 ∧
      (Q).fourierRange x ≠ (Q).dualProj (point 1) :=
  small_shift halfMass (i := d) (j := left) (by decide) (by decide)
    (by
      change Real.sqrt (1/2) ^ 2 + Real.sqrt (1/2) ^ 2 = 1
      rw [Real.sq_sqrt (by norm_num)]
      norm_num) rfl

end CatLib.FusionBialgebra.Klein
