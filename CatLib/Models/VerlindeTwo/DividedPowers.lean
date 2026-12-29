/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:55:23 +08:00
-/
module

public import CatLib.Models.VerlindeTwo.DividedTensor
public import CatLib.HopfAlgebra.Quantum.SL2.WeylPair

/-! # Divided powers in the level-two alcove

On each Weyl module the strings have length at most three. On a pair we
specialize the integral coproduct formula of EGNO §5.6, including order
four where one cannot divide the fourth power by its quantum factorial.
-/

@[expose] public section
noncomputable section
namespace CatLib.VerlindeTwo
open CatLib.QuantumSL2
open QuantumGroup

variable {k : Type} [Field k] {q : k} (hq : IsPrimitiveRoot q 8) (a b : Weight) (d : RootOperator)

theorem normalizedPower_eq_zero {R : Type*} [Ring R] [Algebra k R] {x : R}
    (hx : x ^ 3 = 0) {n : ℕ} (hn : 3 ≤ n) :
    normalizedPower (parameter hq) x n = 0 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [normalizedPower,pow_add,hx,zero_mul,smul_zero]

theorem highest_le_two : highest a ≤ 2 := by cases a <;> decide

theorem dividedPower_above {n : ℕ} (hn : highest a < n) : dividedPower hq a d n = 0 := by
  change (dividedAction hq a).t d n = 0
  rw [dividedAction_eq_weyl]
  exact Weyl.divided_zero _ _ d hn

theorem dividedPower_eq_zero {n : ℕ} (hn : 3 ≤ n) : dividedPower hq a d n = 0 :=
  dividedPower_above hq a d (lt_of_lt_of_le (Nat.lt_succ_of_le (highest_le_two a)) hn)

/-- The support bound depends on the two actual highest weights. -/
theorem pairDividedPower_above {n : ℕ} (hn : highest a + highest b < n) :
    pairDividedPower hq a b d n = 0 := by
  rw [← tensor_dividedAction, dividedAction_eq_weyl, dividedAction_eq_weyl]
  exact DividedOperators.tensor_vanish _ _ _ d (fun _ => Weyl.divided_zero _ _ d)
    (fun _ => Weyl.divided_zero _ _ d) hn

theorem pairDividedPower_eq_zero {n : ℕ} (hn : 4 < n) :
    pairDividedPower hq a b d n = 0 :=
  pairDividedPower_above hq a b d
    (lt_of_le_of_lt (Nat.add_le_add (highest_le_two a) (highest_le_two b)) hn)

theorem factorial_one : quantumFactorial (parameter hq) 1 = 1 := by
  simp [quantumFactorial, Weyl.integer_one _ (parameter_ne_inv hq)]

theorem factorial_two : quantumFactorial (parameter hq) 2 = q-q^3 := by
  rw [quantumFactorial_succ, factorial_one, one_mul]
  exact quantumInteger_two hq

theorem factorial_three : quantumFactorial (parameter hq) 3 = q-q^3 := by
  have hp : (parameter hq : k) = q := rfl
  have hf := fourth hq
  have h1 := Weyl.integer_one _ (parameter_ne_inv hq)
  have h2 := quantumInteger_two hq
  rw [quantumFactorial_succ,factorial_two]
  change _ * quantumInteger k (parameter hq) (2 + 1) = _
  rw [quantumInteger_add,h1,h2,weight_eq,weight_eq,hp,zpow_neg_one,inverse hq]
  norm_num
  grind

/-- The fourth quantum factorial vanishes at this parameter. -/
theorem factorial_four : quantumFactorial (parameter hq) 4 = 0 := by
  rw [quantumFactorial_succ]
  change _ * quantumInteger k (parameter hq) 4 = 0
  norm_num [quantumInteger, show (parameter hq : k) = q by rfl, zpow_neg, fourth hq]

theorem factorial_ne_zero {n : ℕ} (hn : n < 4) : quantumFactorial (parameter hq) n ≠ 0 := by
  have h : q-q^3 ≠ 0 := by
    apply sub_ne_zero.mpr
    intro e
    apply hq.pow_ne_one_of_pos_of_lt (show 2 ≠ 0 by decide) (by decide)
    exact mul_left_cancel₀ (hq.ne_zero (by decide)) (by rw [← pow_succ', ← e, mul_one])
  interval_cases n <;> simp [factorial_one hq,factorial_two hq,factorial_three hq,h]

theorem factorial_mul_normalizedPower {R : Type*} [Ring R] [Algebra k R] {x : R}
    (hx : x ^ 3 = 0) (n : ℕ) :
    quantumFactorial (parameter hq) n • normalizedPower (parameter hq) x n = x^n := by
  apply factorial_smul_normalizedPower
  intro e
  have hn : ¬ n < 4 := fun h => factorial_ne_zero hq h e
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ n by omega)
  rw [pow_add,hx,zero_mul]

theorem quantumInteger_ne_zero {j : ℕ} (hj : 0 < j) (hu : j < 4) :
    quantumInteger k (parameter hq) j ≠ 0 := by
  have he := factorial_ne_zero hq hu
  cases j with
  | zero => omega
  | succ j =>
    rw [quantumFactorial_succ] at he
    exact right_ne_zero_of_mul he

theorem string_nonzero (j : ℕ) (hj : 0 < j) (ha : j ≤ highest a) :
    quantumInteger k (parameter hq) j ≠ 0 :=
  quantumInteger_ne_zero hq hj (by have := highest_le_two a; omega)

theorem pairAction_pow (n : ℕ) :
    pairAction q a b d.gen ^ n = quantumFactorial (parameter hq) n • pairDividedPower hq a b d n := by
  rw [← tensor_dividedAction, ← tensor_action]
  change (DividedOperators.tensor (parameter hq) (dividedAction hq a) (dividedAction hq b)).ops
    d.gen ^ n = _
  rw [dividedAction_eq_weyl, dividedAction_eq_weyl]
  exact DividedOperators.tensor_pow _ _ _ d (Weyl.normalized _ _) (Weyl.normalized _ _)
    (Weyl.conjugate_F _ _) (Weyl.conjugate_E _ _)
    (Weyl.nil_of_factorial _ (string_nonzero hq a) d)
    (Weyl.nil_of_factorial _ (string_nonzero hq b) d) n

/-- Below the wall the two-factor formula agrees with the normalized power. -/
theorem pairDividedPower_of_lt {n : ℕ} (hn : n < 4) :
    pairDividedPower hq a b d n = normalizedPower (parameter hq) (pairAction q a b d.gen) n := by
  rw [normalizedPower,pairAction_pow,inv_smul_smul₀ (factorial_ne_zero hq hn)]

end CatLib.VerlindeTwo
