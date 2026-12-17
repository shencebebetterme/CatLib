/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:50:32 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.SerreCoefficients

/-! # The divided-power formula of EGNO (5.14) and (5.15)

The iterated commutator expands with symmetric Gaussian coefficients.
If the displayed divisions in EGNO exist, the two polynomials differ
only by the invertible scalar [1−aᵢⱼ]!. The integral expansion has no
such restriction.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup
set_option backward.isDefEq.respectTransparency false

variable {k R : Type*} [Field k] [Ring R] [Algebra k R]
open Finset
variable (q : kˣ) (a : ℤ) (x y : R)

private def term (n r : ℕ) := stringCoeff q a n r • (x ^ (n - r) * y * x ^ r)

private lemma mul_term (n r : ℕ) : x * term q a x y n r =
    stringCoeff q a n r • (x ^ (n + 1 - r) * y * x ^ r) := by
  by_cases h : r ≤ n
  · rw [term, mul_smul_comm, Nat.succ_sub h, pow_succ']
    simp only [mul_assoc]
  · simp [term, stringCoeff, quantumChoose_eq_zero q (lt_of_not_ge h)]

private lemma step_term (n r : ℕ) :
    x * term q a x y n (r + 1) - weight q (a + 2 * n) • (term q a x y n r * x) =
      term q a x y (n + 1) (r + 1) := by
  rw [mul_term, term, term, stringCoeff_succ, sub_smul, smul_mul_assoc, smul_smul,
    mul_assoc _ (x ^ r) x, ← pow_succ, Nat.succ_sub_succ_eq_sub]

/-- Explicit expansion of the iterated adjoint with arbitrary starting weight. -/
theorem adString_expansion (n : ℕ) :
    adString q a x y n =
      ∑ r ∈ range (n + 1), stringCoeff q a n r • (x ^ (n - r) * y * x ^ r) := by
  change adString q a x y n = ∑ r ∈ range (n + 1), term q a x y n r
  induction n with
  | zero => simp [term]
  | succ n ih =>
    rw [adString_succ, ih, bracket, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
    have hz : term q a x y n (n + 1) = 0 := by
      simp [term, stringCoeff, quantumChoose_eq_zero q (Nat.lt_succ_self n)]
    have head : x * term q a x y n 0 = term q a x y (n + 1) 0 := by
      rw [mul_term, term, stringCoeff_zero, stringCoeff_zero]
    have shift : ∑ r ∈ range (n + 1), x * term q a x y n r =
        (∑ r ∈ range (n + 1), x * term q a x y n (r + 1)) + term q a x y (n + 1) 0 := by
      rw [← head, ← Finset.sum_range_succ' (fun r => x * term q a x y n r),
        Finset.sum_range_succ _ (n + 1), hz, mul_zero, add_zero]
    rw [shift, add_sub_right_comm, ← Finset.sum_sub_distrib,
      Finset.sum_range_succ' (term q a x y (n + 1))]
    simp only [step_term]

/-- The integral (denominator-free) Serre polynomial. -/
theorem serre_expansion (m : ℕ) : serre q m x y =
    ∑ r ∈ range (m + 2), ((-1 : k) ^ r * quantumChoose q (m + 1) r) •
      (x ^ (m + 1 - r) * y * x ^ r) := by
  rw [serre, adString_expansion]
  refine Finset.sum_congr rfl fun r _ => ?_
  have e : -(m : ℤ) + ((m + 1 : ℕ) : ℤ) - 1 = 0 := by omega
  simp only [stringCoeff, e, mul_zero, weight_zero, mul_one]

/-- The literal expression of (5.14)–(5.15), with m = −aᵢⱼ. -/
def dividedSerre (q : kˣ) (m : ℕ) (x y : R) : R :=
  ∑ r ∈ range (m + 2), ((-1 : k) ^ r /
    (quantumFactorial q r * quantumFactorial q (m + 1 - r))) • (x ^ (m + 1 - r) * y * x ^ r)

/-- When EGNO's denominators are units, clearing them gives the integral relation. -/
theorem serre_eq_factorial_smul (m : ℕ) (h : quantumFactorial q (m + 1) ≠ 0) :
    serre q m x y = quantumFactorial q (m + 1) • dividedSerre q m x y := by
  rw [serre_expansion, dividedSerre, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr' : r ≤ m + 1 := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
  have e := quantumChoose_mul_factorials q _ _ hr'
  have hn := (mul_ne_zero_iff.mp (e.symm ▸ h : quantumChoose q (m + 1) r *
    (quantumFactorial q r * quantumFactorial q (m + 1 - r)) ≠ 0)).2
  rw [smul_smul]
  congr 1
  rw [← mul_div_assoc, eq_div_iff hn, mul_assoc, e, mul_comm]

theorem serre_eq_zero_iff_divided (m : ℕ) (h : quantumFactorial q (m + 1) ≠ 0) :
    serre q m x y = 0 ↔ dividedSerre q m x y = 0 := by
  rw [serre_eq_factorial_smul q x y m h, smul_eq_zero, or_iff_right h]

end CatLib.QuantumGroup
