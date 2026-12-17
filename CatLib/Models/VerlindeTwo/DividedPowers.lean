/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 19:55:23 +08:00
-/
module

public import CatLib.Models.VerlindeTwo.Alcove
public import CatLib.Models.VerlindeTwo.QuantumPlane
import Mathlib.Tactic.FinCases

/-! # Divided powers in the level-two alcove

On each Weyl module the strings have length at most three. On a pair we
specialize the integral coproduct formula of EGNO §5.6, including order
four where one cannot divide the fourth power by its quantum factorial.
-/

@[expose] public section
noncomputable section
namespace CatLib.VerlindeTwo
open QuantumGroup QuantumSL2Generator Matrix
open scoped Kronecker
set_option backward.isDefEq.respectTransparency false

/-- The two choices of root operator for sl₂. -/
inductive RootOperator
  | raise
  | lower
  deriving DecidableEq

def RootOperator.gen : RootOperator → QuantumSL2Generator
  | .raise => E
  | .lower => F

variable {k : Type} [Field k]

section Terms
variable (q : k) (a b : Weight) (d : RootOperator)

/-- The summands are ordered to have the same quantum-plane convention
for the two signs of the root. -/
def firstTerm : Matrix (BasisIndex a × BasisIndex b) (BasisIndex a × BasisIndex b) k :=
  match d with
  | .raise => action q a E ⊗ₖ action q b K
  | .lower => action q a Kinv ⊗ₖ action q b F

def secondTerm : Matrix (BasisIndex a × BasisIndex b) (BasisIndex a × BasisIndex b) k :=
  match d with
  | .raise => (1 : Matrix (BasisIndex a) _ k) ⊗ₖ action q b E
  | .lower => action q a F ⊗ₖ (1 : Matrix (BasisIndex b) _ k)

theorem pairAction_eq_add :
    pairAction q a b d.gen = firstTerm q a b d + secondTerm q a b d := by
  cases d <;> simp [RootOperator.gen,pairAction,firstTerm,secondTerm,add_comm]

theorem action_cube : action q a d.gen ^ 3 = 0 := by
  cases d <;> cases a <;> ext i j <;>
    simp only [BasisIndex, highest] at i j <;> fin_cases i <;> fin_cases j <;>
    simp [pow_succ, Matrix.mul_apply, BasisIndex, highest, Fin.sum_univ_succ,
      action, RootOperator.gen]

theorem kronecker_pow {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m m k) (B : Matrix n n k) (r : ℕ) : (A ⊗ₖ B)^r = (A^r) ⊗ₖ (B^r) := by
  induction r with
  | zero => simp only [pow_zero,one_kronecker_one]
  | succ r ih => rw [pow_succ,ih,← mul_kronecker_mul,← pow_succ,← pow_succ]

theorem firstTerm_cube : firstTerm q a b d ^ 3 = 0 := by
  cases d with
  | raise => rw [firstTerm,kronecker_pow,show action q a E ^ 3 = 0 from
      action_cube q a .raise,zero_kronecker]
  | lower => rw [firstTerm,kronecker_pow,show action q b F ^ 3 = 0 from
      action_cube q b .lower,kronecker_zero]

theorem secondTerm_cube : secondTerm q a b d ^ 3 = 0 := by
  cases d with
  | raise => rw [secondTerm,kronecker_pow,show action q b E ^ 3 = 0 from
      action_cube q b .raise,kronecker_zero]
  | lower => rw [secondTerm,kronecker_pow,show action q a F ^ 3 = 0 from
      action_cube q a .lower,zero_kronecker]

end Terms

variable {q : k} (hq : IsPrimitiveRoot q 8) (a b : Weight) (d : RootOperator)

/-- Specialization on one Weyl module. Only orders zero, one and two survive. -/
def dividedPower (n : ℕ) := normalizedPower (parameter hq) (action q a d.gen) n

/-- Specialization on the tensor product using its integral coproduct. -/
def pairDividedPower (n : ℕ) :=
  dividedSum (parameter hq) (firstTerm q a b d) (secondTerm q a b d) n

theorem normalizedPower_eq_zero {R : Type*} [Ring R] [Algebra k R] {x : R}
    (hx : x ^ 3 = 0) {n : ℕ} (hn : 3 ≤ n) :
    normalizedPower (parameter hq) x n = 0 := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [normalizedPower,pow_add,hx,zero_mul,smul_zero]

theorem dividedPower_eq_zero {n : ℕ} (hn : 3 ≤ n) : dividedPower hq a d n = 0 :=
  normalizedPower_eq_zero hq (action_cube q a d) hn

theorem pairDividedPower_eq_zero {n : ℕ} (hn : 4 < n) :
    pairDividedPower hq a b d n = 0 := by
  unfold pairDividedPower dividedSum
  apply Finset.sum_eq_zero
  intro r _
  by_cases hr : 3 ≤ r
  · rw [normalizedPower_eq_zero hq (firstTerm_cube q a b d) hr,zero_mul,smul_zero]
  · rw [normalizedPower_eq_zero hq (secondTerm_cube q a b d) (show 3 ≤ n-r by omega),
      mul_zero,smul_zero]

theorem quantumPlane_relation [CharZero k] : secondTerm q a b d * firstTerm q a b d =
    QuantumGroup.weight (parameter hq) (-2) • (firstTerm q a b d * secondTerm q a b d) := by
  cases d with
  | raise =>
    have h : action q b K * action q b E =
        QuantumGroup.weight (parameter hq) 2 • (action q b E * action q b K) := by
      rw [weight_eq,show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl,zpow_natCast,
        ← smul_mul_assoc,← (relations hq b).conjugate_E,mul_assoc,
        (relations hq b).inv_left,mul_one]
    have e := weight_swap (parameter hq) h
    rw [weight_inv] at e
    rw [firstTerm,secondTerm,← mul_kronecker_mul,← mul_kronecker_mul,
      Matrix.one_mul,Matrix.mul_one,e,kronecker_smul]
  | lower =>
    have e : action q a F * action q a Kinv =
        QuantumGroup.weight (parameter hq) (-2) • (action q a Kinv * action q a F) := by
      rw [weight_eq,zpow_neg,show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl,zpow_natCast,
        ← inv_pow,← mul_smul_comm,← (relations hq a).conjugate_F,← mul_assoc,
        ← mul_assoc,(relations hq a).inv_left,one_mul]
    rw [firstTerm,secondTerm,← mul_kronecker_mul,← mul_kronecker_mul,
      Matrix.one_mul,Matrix.mul_one,e,smul_kronecker]

theorem factorial_one : quantumFactorial (parameter hq) 1 = 1 := by
  have hp : (parameter hq : k) = q := rfl
  have h : q ≠ q⁻¹ := by
    intro e
    apply hq.pow_ne_one_of_pos_of_lt (show 2 ≠ 0 by decide) (by decide)
    rw [sq,← mul_inv_cancel₀ (hq.ne_zero (by decide))]
    exact congrArg (q * ·) e
  norm_num [quantumFactorial, quantumInteger, hp, div_self (sub_ne_zero.mpr h)]

theorem factorial_two : quantumFactorial (parameter hq) 2 = q-q^3 := by
  have hp : (parameter hq : k) = q := rfl
  have h1 : quantumInteger k (parameter hq) 1 = 1 := by
    simpa [quantumFactorial] using factorial_one hq
  rw [quantumFactorial_succ,factorial_one,one_mul]
  change quantumInteger k (parameter hq) (1 + 1) = _
  rw [quantumInteger_add,h1,weight_eq,weight_eq,hp,zpow_one,zpow_neg_one,inverse hq]
  ring

theorem factorial_three : quantumFactorial (parameter hq) 3 = q-q^3 := by
  have hp : (parameter hq : k) = q := rfl
  have hf := fourth hq
  have h1 : quantumInteger k (parameter hq) 1 = 1 := by
    simpa [quantumFactorial] using factorial_one hq
  have h2 : quantumInteger k (parameter hq) 2 = q-q^3 := by
    simpa [quantumFactorial_succ,factorial_one hq,h1] using factorial_two hq
  rw [quantumFactorial_succ,factorial_two]
  change _ * quantumInteger k (parameter hq) (2 + 1) = _
  rw [quantumInteger_add,h1,h2,weight_eq,weight_eq,hp,zpow_neg_one,inverse hq]
  norm_num
  grind

/-- The fourth quantum factorial vanishes at this parameter. -/
theorem factorial_four : quantumFactorial (parameter hq) 4 = 0 := by
  have hp : (parameter hq : k) = q := rfl
  have h4 : quantumInteger k (parameter hq) 4 = 0 := by
    change quantumInteger k (parameter hq) (2 + 2) = _
    rw [quantumInteger_add,← add_mul,weight_eq,weight_eq,hp,zpow_neg]
    have hf := fourth hq
    have e : (q ^ 2)⁻¹ = -q ^ 2 := by
      apply inv_eq_of_mul_eq_one_right
      grind
    norm_num [e]
  rw [quantumFactorial_succ]
  change _ * quantumInteger k (parameter hq) 4 = 0
  rw [h4,mul_zero]

variable [CharZero k]

theorem factorial_ne_zero {n : ℕ} (hn : n < 4) : quantumFactorial (parameter hq) n ≠ 0 := by
  have hf := fourth hq
  have h : q-q^3 ≠ 0 := by grind
  interval_cases n <;> simp [factorial_one hq,factorial_two hq,factorial_three hq,h]

theorem factorial_mul_normalizedPower {R : Type*} [Ring R] [Algebra k R] {x : R}
    (hx : x ^ 3 = 0) (n : ℕ) :
    quantumFactorial (parameter hq) n • normalizedPower (parameter hq) x n = x^n := by
  by_cases hn : n < 4
  · rw [normalizedPower,smul_inv_smul₀ (factorial_ne_zero hq hn)]
  · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ n by omega)
    rw [normalizedPower,pow_add,hx,zero_mul,smul_zero,smul_zero]

theorem pairAction_pow (n : ℕ) :
    pairAction q a b d.gen ^ n = quantumFactorial (parameter hq) n • pairDividedPower hq a b d n := by
  rw [pairAction_eq_add]
  exact QuantumPlane.pow_eq_dividedSum _ _ _ (quantumPlane_relation hq a b d)
    (factorial_mul_normalizedPower hq (firstTerm_cube q a b d))
    (factorial_mul_normalizedPower hq (secondTerm_cube q a b d)) n

/-- Below the wall the two-factor formula agrees with the normalized power. -/
theorem pairDividedPower_of_lt {n : ℕ} (hn : n < 4) :
    pairDividedPower hq a b d n = normalizedPower (parameter hq) (pairAction q a b d.gen) n := by
  rw [normalizedPower,pairAction_pow,inv_smul_smul₀ (factorial_ne_zero hq hn)]

end CatLib.VerlindeTwo
