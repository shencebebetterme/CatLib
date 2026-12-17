/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 16:49:28 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.SerreCoefficients
public import CatLib.HopfAlgebra.Quantum.SerreSum

/-! # The divided-power coproduct for a quantum plane

If `yx = q⁻² xy`, the coefficient of `x^r y^s` in `(x+y)^(r+s)` is
the symmetric Gaussian coefficient times `q^(-rs)`. This normal ordering
works for both simple root coproducts of EGNO 5.7.2. Dividing generically gives a
formula in divided powers valid at the wall, where the new operator
cannot be recovered by division after specialization.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup
open Finset
set_option backward.isDefEq.respectTransparency false

variable {k R : Type*} [Field k] [Ring R] [Algebra k R] (q : kˣ) (x y : R)

/-- The usual normalized power. When the factorial vanishes, only
use this on factors for which the power already vanishes. -/
def normalizedPower (n : ℕ) := (quantumFactorial q n)⁻¹ • x ^ n

/-- The ordered coproduct sum for divided powers on two factors. -/
def dividedSum (n : ℕ) :=
  ∑ r ∈ range (n+1), weight q (-(r : ℤ) * ((n : ℤ) - r)) •
    (normalizedPower q x r * normalizedPower q y (n-r))

namespace QuantumPlane

def term (n r : ℕ) :=
  (weight q (-(r : ℤ) * ((n : ℤ) - r)) * quantumChoose q n r) • (x^r * y^(n-r))

theorem term_zero_of_lt {n r : ℕ} (h : n < r) : term q x y n r = 0 := by
  simp [term,quantumChoose_eq_zero q h]

theorem left (n r : ℕ) :
    x * term q x y n r =
    (weight q (-((r : ℤ)+1)*((n : ℤ)-r)) * (weight q ((n : ℤ)-r) * quantumChoose q n r)) •
      (x^(r+1) * y^(n-r)) := by
  rw [term,mul_smul_comm,← mul_assoc x,pow_succ',← mul_assoc,← weight_add,
    show -((r : ℤ)+1)*((n : ℤ)-r) + ((n : ℤ)-r) = -(r : ℤ)*((n : ℤ)-r) by ring]

variable (h : y * x = weight q (-2) • (x * y))
include h

theorem commute_pow (r : ℕ) :
    y * x^r = weight q (-2*r) • (x^r * y) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, Nat.cast_succ,show (-2 : ℤ) * ((r : ℤ)+1) = -2*r + -2 by ring]
    exact weight_mul q ih h

theorem right (n r : ℕ) :
    y * term q x y n r =
    (weight q (-(r : ℤ)*((n : ℤ)+1-r)) * (weight q (-(r : ℤ)) * quantumChoose q n r)) •
      (x^r * y^(n+1-r)) := by
  by_cases hr : r ≤ n
  · rw [term,mul_smul_comm,← mul_assoc y,commute_pow q x y h,smul_mul_assoc,
      mul_assoc (x ^ r),← pow_succ',show n-r+1 = n+1-r by omega,smul_smul,
      mul_right_comm,← weight_add,← mul_assoc,← weight_add,
      show -(r : ℤ)*((n : ℤ)-r)+ -2*r = -(r : ℤ)*((n : ℤ)+1-r)+ -r by ring]
  · simp [term,quantumChoose_eq_zero q (lt_of_not_ge hr)]

theorem step (n r : ℕ) : y * term q x y n (r+1) + x * term q x y n r =
    term q x y (n+1) (r+1) := by
  rw [right q x y h, left, term, Nat.cast_succ, Nat.cast_succ,
    Nat.succ_sub_succ_eq_sub, quantumChoose_succ, mul_add, add_smul,
    show (n : ℤ)+1-(r+1) = n-r by ring]

/-- Quantum binomial expansion in the coproduct convention `E ⊗ K + 1 ⊗ E`. -/
theorem add_pow (n : ℕ) : (x+y)^n = ∑ r ∈ range (n+1), term q x y n r := by
  induction n with
  | zero => simp [term]
  | succ n ih =>
    have head : y * term q x y n 0 = term q x y (n+1) 0 := by simp [term,pow_succ']
    have shift : ∑ r ∈ range (n+1), y * term q x y n r =
        (∑ r ∈ range (n+1), y * term q x y n (r+1)) + term q x y (n+1) 0 := by
      rw [← head,← Finset.sum_range_succ' (fun r => y * term q x y n r),
        Finset.sum_range_succ _ (n+1),term_zero_of_lt _ _ _ (Nat.lt_succ_self n),
        mul_zero,add_zero]
    rw [pow_succ',ih,add_mul,Finset.mul_sum,Finset.mul_sum,shift,add_comm,
      add_right_comm,← Finset.sum_add_distrib,Finset.sum_range_succ' (term q x y (n+1))]
    simp only [step q x y h]

/-- Clear denominators on the factors only. No nonvanishing hypothesis
on the factorial of the total order occurs. -/
theorem pow_eq_dividedSum (hx : ∀ r, quantumFactorial q r • normalizedPower q x r = x^r)
    (hy : ∀ r, quantumFactorial q r • normalizedPower q y r = y^r) (n : ℕ) :
    (x+y)^n = quantumFactorial q n • dividedSum q x y n := by
  rw [add_pow q x y h,dividedSum,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  have e := quantumChoose_mul_factorials q n r (Nat.le_of_lt_succ (mem_range.mp hr))
  rw [term,← hx,← hy,smul_mul_assoc,mul_smul_comm,smul_smul,smul_smul,
    mul_assoc,mul_assoc,e,smul_smul,mul_comm]

end QuantumPlane

end CatLib.QuantumGroup
