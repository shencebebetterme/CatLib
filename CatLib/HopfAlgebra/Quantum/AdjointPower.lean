/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:15:17 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.HigherSerre

/-! # Highest divided adjoints of powers

At the largest allowed order only one split survives in the iterated
twisted Leibniz rule. Its Gaussian coefficient cancels on passing to
divided adjoints over the generic field. This computes all divided
orders from the first root vector before specialization.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Adjoint
open Finset
set_option backward.isDefEq.respectTransparency false
variable {k R : Type} [Field k] [Ring R] [Algebra k R] (q : kˣ) (x : R)

private theorem first (a : ℤ) (y : R) (r : ℕ) : adString q a x y (r+1) =
    adString q (a+2) x (bracket (weight q a) x y) r := by
  induction r with
  | zero => simp [adString_succ]
  | succ r ih =>
    rw [adString_succ, ih, adString_succ, Nat.cast_succ,
      show a + 2*((r : ℤ)+1) = a+2+2*r by ring]

private theorem scale (a : ℤ) (y : R) (r : ℕ) (u : k) :
    adString q a x (u • y) r = u • adString q a x y r := by
  simpa using adString_smul q a x y 1 u r

private theorem vanish (a : ℤ) (r : ℕ) : adString q a x (0 : R) r = 0 := by
  simpa only [zero_smul] using scale q x a x r 0

private theorem step (a b : ℤ) (y z : R) (r : ℕ) :
    adString q (a+b) x (y*z) (r+1) =
      adString q ((a+2)+b) x (bracket (weight q a) x y * z) r +
      weight q a • adString q (a+(b+2)) x (y * bracket (weight q b) x z) r := by
  have e : bracket (weight q (a+b)) x (y*z) =
      bracket (weight q a) x y * z + weight q a • (y * bracket (weight q b) x z) := by
    simp only [bracket, weight_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
      smul_sub, smul_smul, mul_assoc]
    abel
  rw [first, e, adString_add, scale, show a+2+b = a+b+2 by abel, add_assoc a b 2]

/-- Highest order of the iterated Leibniz rule with arbitrary starting exponents. -/
theorem product {a b : ℤ} {y z : R} {m n : ℕ}
    (hy : adString q⁻¹ a x y (m+1) = 0) (hz : adString q⁻¹ b x z (n+1) = 0) :
    adString q⁻¹ (a+b) x (y*z) (m+n) =
      (weight q (-(a+m)*n) * quantumChoose q (m+n) n) •
        (adString q⁻¹ a x y m * adString q⁻¹ b x z n) := by
  have hy' := hy
  have hz' := hz
  rw [first] at hy' hz'
  cases m with
  | zero =>
    cases n with
    | zero => simp
    | succ n =>
      rw [adString_zero] at hy'
      rw [Nat.zero_add, step, hy', zero_mul, vanish, zero_add]
      have e := product hy hz'
      rw [Nat.zero_add] at e
      rw [e, ← first q⁻¹ x b z n]
      simp only [Nat.cast_zero, add_zero, quantumChoose_self, mul_one, weight_inv,
        smul_smul, ← weight_add, Nat.cast_succ]
      congr 2
      ring
  | succ m =>
    cases n with
    | zero =>
      rw [adString_zero] at hz'
      have e := product hy' hz
      rw [Nat.add_zero] at e
      rw [Nat.add_zero, step, hz', mul_zero, vanish, smul_zero, add_zero, e]
      simp [← first]
    | succ n =>
      rw [Nat.add_succ, step, show m+1+n = m+(n+1) by omega,
        product hy' hz, show m+(n+1) = m+1+n by omega,
        product hy hz', ← first q⁻¹ x a y m, ← first q⁻¹ x b z n, weight_inv,
        smul_smul, ← add_smul, quantumChoose_succ, mul_add]
      congr 1
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← weight_add, ← weight_add, ← weight_add]
      push_cast
      ring_nf
termination_by m+n

/-- The top divided adjoint is multiplicative on powers of a Serre generator. -/
theorem power (y z : R) (m : ℕ) (h : serre q m x y = 0)
    (he : adString q⁻¹ (-(m : ℤ)) x y m = quantumFactorial q m • z) (n : ℕ) :
    adString q⁻¹ (-((n*m : ℕ) : ℤ)) x (y^n) (n*m) =
      quantumFactorial q (n*m) • z^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hz := (serre_inv q x y m).trans h
    have hv := adString_pow_zero q⁻¹ x y m hz n _ (Nat.lt_succ_self _)
    rw [pow_succ, Nat.succ_mul, Nat.cast_add, neg_add, product q x hv hz,
      neg_add_cancel, neg_zero, zero_mul, weight_zero, one_mul, ih, he, smul_mul_assoc,
      mul_smul_comm, smul_smul, smul_smul, mul_assoc,
      mul_comm (quantumFactorial q (n*m)) (quantumFactorial q m), pow_succ]
    have e := quantumChoose_mul_factorials q (n*m+m) m (by omega)
    rw [Nat.add_sub_cancel] at e
    rw [e]

/-- Explicit summation for the top divided adjoint in a generic algebra. -/
theorem sum_formula (y : R) (u : ℕ → R) (hu : ∀ n, x^n = quantumFactorial q n • u n)
    (r : ℕ) :
    adString q⁻¹ (-(r : ℤ)) x y r =
      quantumFactorial q r • ∑ b ∈ range (r+1), (-weight q 1)^b • (u (r-b) * y * u b) := by
  rw [adString_inv, adString_expansion, Finset.smul_sum]
  refine sum_congr rfl fun b hb => ?_
  have hb' := Nat.le_of_lt_succ (mem_range.mp hb)
  have e : stringCoeff q (-(-(r : ℤ)) - 2 * ((r : ℤ) - 1)) r b =
      (-weight q 1)^b * quantumChoose q r b := by
    rw [stringCoeff, weight_eq, weight_eq,
      show (b : ℤ) * (-(-(r : ℤ)) - 2 * ((r : ℤ) - 1) + r - 1) = b by ring,
      zpow_natCast, zpow_one, neg_pow (q : k)]
  rw [e, hu, hu, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul, smul_smul]
  apply congrArg (· • (u (r-b) * y * u b))
  rw [mul_assoc, mul_assoc, mul_comm (quantumFactorial _ (_-b)),
    quantumChoose_mul_factorials _ _ b hb', mul_comm]

/-- Power normalization for every order, with no restriction on the edge multiplicity. -/
theorem divided_power (p : kˣ) (y z : R) (u v : ℕ → R)
    (hu : ∀ r, x^r = quantumFactorial q r • u r)
    (hv : ∀ r, y^r = quantumFactorial p r • v r)
    (m : ℕ) (h : serre q m x y = 0)
    (he : adString q⁻¹ (-(m : ℤ)) x y m = quantumFactorial q m • z)
    (n : ℕ) (hn : quantumFactorial q (n*m) ≠ 0) :
    quantumFactorial p n •
      (∑ b ∈ range (n*m+1), (-weight q 1)^b • (u (n*m-b) * v n * u b)) = z^n := by
  have e := power q x y z m h he n
  rw [hv, scale, sum_formula q x _ u hu, smul_comm] at e
  exact smul_right_injective _ hn e

end CatLib.QuantumGroup.Adjoint
