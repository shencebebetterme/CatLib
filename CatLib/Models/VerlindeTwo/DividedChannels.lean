/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 20:01:50 +08:00
-/
module

public import CatLib.Models.VerlindeTwo.DividedTensor

/-! # Divided intertwiners for the Clebsch–Gordan maps

For two alcove factors the tensor formula agrees with the specialization
computed on the quantum plane. For the lowering operator the term of order
r in the first summand of the quantum plane acts on the second factor.
-/

@[expose] public section
noncomputable section
namespace CatLib.VerlindeTwo
open Matrix QuantumSL2Generator QuantumGroup
open scoped Kronecker
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k : Type} [Field k] {q : k} (hq : IsPrimitiveRoot q 8) (a b c : Weight)

local notation "act" => dividedAction hq
local notation "pair" => DividedOperators.tensor (parameter hq) (act a) (act b)

/-- The divided coproduct in tensor-word notation agrees with the
ordered coproduct formula on the two quantum-plane summands. -/
theorem tensor_dividedAction (d : RootOperator) (n : ℕ) :
    (pair).t d n = pairDividedPower hq a b d n := by
  rw [DividedOperators.tensor_t,pairDividedPower,dividedSum]
  cases d with
  | raise =>
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply Finset.sum_congr rfl
    intro r hr
    have h := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
    simp only [DividedOperators.term,dividedAction,dividedPower,RootOperator.gen,
      firstTerm,secondTerm,normalizedPower,kronecker_pow,one_pow,Nat.cast_sub h]
    rw [← smul_kronecker (quantumFactorial (parameter hq) r)⁻¹,← kronecker_smul _ (1 : Matrix (BasisIndex a) _ k),
      ← mul_kronecker_mul,Matrix.mul_one]
  | lower =>
    rw [← Finset.Nat.sum_antidiagonal_swap,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply Finset.sum_congr rfl
    intro r hr
    have h := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
    simp only [Prod.swap,DividedOperators.term,dividedAction,dividedPower,RootOperator.gen,
      firstTerm,secondTerm,normalizedPower,kronecker_pow,one_pow,Nat.cast_sub h]
    rw [← kronecker_smul (quantumFactorial (parameter hq) r)⁻¹,← smul_kronecker _ _ (1 : Matrix (BasisIndex b) _ k),
      ← mul_kronecker_mul,Matrix.mul_one,neg_mul,mul_comm _ (r : ℤ),← neg_mul]

variable [CharZero k]

theorem inc_divided : DividedIntertwines pair (act c) (inc q a b c) where
  basic := by
    change Intertwines (tensor (action q a) (action q b)) (action q c) _
    rw [tensor_action]
    exact inc_intertwines hq a b c
  powers d n := by
    rw [tensor_dividedAction]
    exact inc_dividedPower hq a b c d n
  weights _ _ h := inc_weight hq h

theorem proj_divided : DividedIntertwines (act c) pair (proj q a b c) where
  basic := by
    change Intertwines (action q c) (tensor (action q a) (action q b)) _
    rw [tensor_action]
    exact fun g => (proj_intertwines hq a b c g).symm
  powers d n := by
    rw [tensor_dividedAction]
    exact (proj_dividedPower hq a b c d n).symm
  weights _ _ h := (proj_weight hq h).symm

end CatLib.VerlindeTwo
