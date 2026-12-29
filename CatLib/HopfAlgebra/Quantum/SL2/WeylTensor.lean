/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
The divided coproduct calculation generalizes Models.VerlindeTwo.DividedChannels.
-/
module

public import CatLib.HopfAlgebra.Quantum.SL2.DividedTensor
public import CatLib.HopfAlgebra.Quantum.SerreSum

/-! # Integral tensor operators on modules with short root strings

The two terms of each coproduct form a quantum plane. Clearing the
factorials of the individual strings identifies the divided coproduct
even when the factorial of the total degree vanishes.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumSL2
open Matrix QuantumSL2Generator QuantumGroup
open scoped Kronecker
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

variable {k I J : Type} [Field k] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

namespace Operators
variable (u : kˣ) (A : Operators k I) (B : Operators k J) (d : RootOperator)

/-- The first ordered summand of the root coproduct. -/
abbrev firstTerm : Matrix (I × J) (I × J) k :=
  match d with
  | .raise => A E ⊗ₖ B K
  | .lower => A Kinv ⊗ₖ B F

abbrev secondTerm : Matrix (I × J) (I × J) k :=
  match d with
  | .raise => (1 : Matrix I I k) ⊗ₖ B E
  | .lower => A F ⊗ₖ (1 : Matrix J J k)

omit [Fintype I] [Fintype J] in
theorem tensor_root :
    tensor A B d.gen = firstTerm A B d + secondTerm A B d := by
  cases d <;> simp [RootOperator.gen,tensor,firstTerm,secondTerm,add_comm]

theorem quantumPlane
    (hF : A F * A Kinv = weight u (-2) • (A Kinv * A F))
    (hE : B K * B E = weight u 2 • (B E * B K)) :
    secondTerm A B d * firstTerm A B d =
      weight u (-2) • (firstTerm A B d * secondTerm A B d) := by
  cases d with
  | raise =>
    have h := weight_swap u hE
    rw [weight_inv] at h
    rw [firstTerm,secondTerm,← mul_kronecker_mul,← mul_kronecker_mul,
      Matrix.one_mul,Matrix.mul_one,h,kronecker_smul]
  | lower =>
    rw [firstTerm,secondTerm,← mul_kronecker_mul,← mul_kronecker_mul,
      Matrix.mul_one,Matrix.one_mul,hF,smul_kronecker]

theorem firstTerm_pow_eq_zero {r : ℕ} (ha : A d.gen ^ r = 0) (hb : B d.gen ^ r = 0) :
    firstTerm A B d ^ r = 0 := by
  cases d <;> simp only [RootOperator.gen] at ha hb <;> simp [firstTerm,kronecker_pow,ha,hb]

theorem secondTerm_pow_eq_zero {r : ℕ} (ha : A d.gen ^ r = 0) (hb : B d.gen ^ r = 0) :
    secondTerm A B d ^ r = 0 := by
  cases d <;> simp only [RootOperator.gen] at ha hb <;> simp [secondTerm,kronecker_pow,ha,hb]

end Operators

/-- The factorial may vanish if the corresponding power already vanishes. -/
theorem factorial_smul_normalizedPower {R : Type*} [Ring R] [Algebra k R]
    (u : kˣ) (x : R) (r : ℕ) (h : quantumFactorial u r = 0 → x ^ r = 0) :
    quantumFactorial u r • normalizedPower u x r = x ^ r := by
  by_cases e : quantumFactorial u r = 0
  · rw [h e, e, zero_smul]
  · rw [normalizedPower, smul_inv_smul₀ e]

namespace DividedOperators
variable (u : kˣ) (A : DividedOperators k I) (B : DividedOperators k J) (d : RootOperator)

/-- An action where each divided power is the normalized ordinary power. -/
def IsNormalized : Prop := ∀ d r, A.t d r = normalizedPower u (A.ops d.gen) r

theorem tensor_normalized (ha : A.IsNormalized u) (hb : B.IsNormalized u) (n : ℕ) :
    (tensor u A B).t d n =
      dividedSum u (Operators.firstTerm A.ops B.ops d) (Operators.secondTerm A.ops B.ops d) n := by
  rw [tensor_t,dividedSum]
  cases d with
  | raise =>
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply Finset.sum_congr rfl
    intro r hr
    have h := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
    simp only [term,ha _ _,hb _ _,RootOperator.gen,Operators.firstTerm,Operators.secondTerm,normalizedPower,
      kronecker_pow,one_pow,Nat.cast_sub h]
    rw [← smul_kronecker (quantumFactorial u r)⁻¹,← kronecker_smul _ (1 : Matrix I I k),
      ← mul_kronecker_mul,Matrix.mul_one]
  | lower =>
    rw [← Finset.Nat.sum_antidiagonal_swap,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply Finset.sum_congr rfl
    intro r hr
    have h := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
    simp only [Prod.swap,term,ha _ _,hb _ _,RootOperator.gen,Operators.firstTerm,Operators.secondTerm,
      normalizedPower,kronecker_pow,one_pow,Nat.cast_sub h]
    rw [← kronecker_smul (quantumFactorial u r)⁻¹,← smul_kronecker _ _ (1 : Matrix J J k),
      ← mul_kronecker_mul,Matrix.mul_one,neg_mul,mul_comm _ (r : ℤ),← neg_mul]

/-- The tensor action killed above the sum of two string lengths. -/
theorem tensor_vanish {a b n : ℕ}
    (ha : ∀ r, a < r → A.t d r = 0) (hb : ∀ r, b < r → B.t d r = 0)
    (h : a+b < n) : (tensor u A B).t d n = 0 := by
  rw [tensor_t]
  refine Finset.sum_eq_zero fun ⟨i,j⟩ hij => ?_
  have e : i+j = n := Finset.mem_antidiagonal.mp hij
  by_cases hi : a < i
  · cases d <;> simp [term,ha i hi]
  · cases d <;> simp [term,hb j (by omega)]

/-- Sufficient bounds for recovering ordinary powers from divided powers. -/
theorem tensor_pow
    (ha : A.IsNormalized u) (hb : B.IsNormalized u)
    (hF : A.ops F * A.ops Kinv = weight u (-2) • (A.ops Kinv * A.ops F))
    (hE : B.ops K * B.ops E = weight u 2 • (B.ops E * B.ops K))
    (nilA : ∀ r, quantumFactorial u r = 0 → A.ops d.gen ^ r = 0)
    (nilB : ∀ r, quantumFactorial u r = 0 → B.ops d.gen ^ r = 0)
    (n : ℕ) :
    (tensor u A B).ops d.gen ^ n = quantumFactorial u n • (tensor u A B).t d n := by
  rw [tensor_normalized u A B d ha hb]
  change QuantumSL2.tensor A.ops B.ops d.gen ^ n = _
  rw [Operators.tensor_root]
  apply QuantumPlane.pow_eq_dividedSum _ _ _ (Operators.quantumPlane u A.ops B.ops d hF hE)
  · exact fun r => factorial_smul_normalizedPower u _ r fun e =>
      Operators.firstTerm_pow_eq_zero _ _ _ (nilA r e) (nilB r e)
  · exact fun r => factorial_smul_normalizedPower u _ r fun e =>
      Operators.secondTerm_pow_eq_zero _ _ _ (nilA r e) (nilB r e)

end DividedOperators

end CatLib.QuantumSL2
