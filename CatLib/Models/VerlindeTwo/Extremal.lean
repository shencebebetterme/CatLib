/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:57:22 +08:00
-/
module

public import CatLib.Models.VerlindeTwo.DividedPowers
import Mathlib.Tactic.FinCases

/-! # The divided powers at the wall

Only the split 4 = 2 + 2 can contribute. The coefficient q⁻⁴ and the
torus squared on the extremal output both equal −1. Thus the surviving
matrix entry on the tensor product of two vectors is exactly 1.
-/

@[expose] public section
noncomputable section
namespace CatLib.VerlindeTwo
open CatLib.QuantumSL2
open Weight QuantumGroup QuantumSL2Generator Matrix
open scoped Kronecker
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- The length-two string, as a matrix unit between opposite extremal vectors. -/
def squareUnit (k : Type) [Field k] :
    (a : Weight) → RootOperator → Matrix (BasisIndex a) (BasisIndex a) k
  | vector, .raise => single 0 2 1
  | vector, .lower => single 2 0 1
  | vacuum, _ => 0
  | spin, _ => 0

variable {k : Type} [Field k] {q : k} (hq : IsPrimitiveRoot q 8) (a b : Weight)
  (d : RootOperator)

theorem action_sq :
    action q a d.gen ^ 2 = quantumFactorial (parameter hq) 2 • squareUnit k a d := by
  rw [factorial_two]
  cases d <;> cases a <;> ext i j <;>
    simp only [BasisIndex, highest] at i j <;> fin_cases i <;> fin_cases j <;>
    simp [sq, mul_apply, BasisIndex, highest, Fin.sum_univ_succ,
      action, RootOperator.gen, squareUnit]

def _root_.CatLib.QuantumSL2.RootOperator.cartan : RootOperator → QuantumSL2Generator
  | .raise => K
  | .lower => Kinv

include hq in
theorem cartan_sq_mul_squareUnit :
    action q a d.cartan ^ 2 * squareUnit k a d = (-1 : k) • squareUnit k a d := by
  have hf := fourth hq
  cases d <;> cases a <;> try simp only [squareUnit,Matrix.mul_zero,smul_zero]
  all_goals
    ext i j
    simp only [BasisIndex, highest] at i j
    fin_cases i <;> fin_cases j <;>
      norm_num [sq, mul_apply, BasisIndex, highest, Fin.sum_univ_succ, torus,
        action, RootOperator.cartan, single_apply]
    grind

/-- All summands except the middle one vanish on two alcove modules. -/
theorem fourth_middle :
    pairDividedPower hq a b d 4 = (-1 : k) •
      (normalizedPower (parameter hq) (firstTerm q a b d) 2 *
       normalizedPower (parameter hq) (secondTerm q a b d) 2) := by
  unfold pairDividedPower dividedSum
  rw [Finset.sum_eq_single 2]
  · have hp : (parameter hq : k) = q := rfl
    rw [weight_eq,hp]
    norm_num [zpow_neg,fourth hq]
  · intro r _ hr
    by_cases h : 3 ≤ r
    · rw [normalizedPower_eq_zero hq (firstTerm_cube q a b d) h,zero_mul,smul_zero]
    · rw [normalizedPower_eq_zero hq (secondTerm_cube q a b d) (show 3 ≤ 4-r by omega),
        mul_zero,smul_zero]
  · simp


theorem dividedPower_two : dividedPower hq a d 2 = squareUnit k a d := by
  rw [dividedPower,normalizedPower,action_sq hq,inv_smul_smul₀ (factorial_ne_zero hq (by decide))]

/-- The two minus signs cancel. -/
theorem pairDividedPower_four :
    pairDividedPower hq a b d 4 = squareUnit k a d ⊗ₖ squareUnit k b d := by
  have ha := dividedPower_two hq a d
  have hb := dividedPower_two hq b d
  unfold dividedPower normalizedPower at ha hb
  rw [fourth_middle,normalizedPower,normalizedPower]
  cases d with
  | raise =>
    have he := cartan_sq_mul_squareUnit hq b .raise
    simp only [RootOperator.gen,RootOperator.cartan] at ha hb he
    rw [firstTerm,secondTerm,kronecker_pow,kronecker_pow,one_pow,
      ← smul_kronecker,← kronecker_smul _ (1 : Matrix (BasisIndex a) _ k),
      ha,hb,← mul_kronecker_mul,Matrix.mul_one,he,
      kronecker_smul,smul_smul,neg_mul_neg,one_mul,one_smul]
  | lower =>
    have he := cartan_sq_mul_squareUnit hq a .lower
    simp only [RootOperator.gen,RootOperator.cartan] at ha hb he
    rw [firstTerm,secondTerm,kronecker_pow,kronecker_pow,one_pow,
      ← kronecker_smul,← smul_kronecker _ _ (1 : Matrix (BasisIndex b) _ k),
      ha,hb,← mul_kronecker_mul,Matrix.mul_one,he,
      smul_kronecker,smul_smul,neg_mul_neg,one_mul,one_smul]

theorem pairDividedPower_four_eq_zero (h : a ≠ vector ∨ b ≠ vector) :
    pairDividedPower hq a b d 4 = 0 := by
  rw [pairDividedPower_four]
  cases a <;> cases b <;> simp [squareUnit] at h ⊢

theorem vector_raise_four :
    pairDividedPower hq vector vector .raise 4 = single (0,0) (2,2) 1 := by
  rw [pairDividedPower_four,squareUnit,single_kronecker_single,one_mul]

theorem vector_lower_four :
    pairDividedPower hq vector vector .lower 4 = single (2,2) (0,0) 1 := by
  rw [pairDividedPower_four,squareUnit,single_kronecker_single,one_mul]

end CatLib.VerlindeTwo
