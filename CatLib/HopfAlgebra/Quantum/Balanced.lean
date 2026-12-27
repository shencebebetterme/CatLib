/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-27 16:43:29 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.SerreCoefficients

/-!
# Symmetry of the balanced Gaussian binomial

The two Pascal recurrences commute, so reflection of a row preserves the
coefficients even when quantum factorials vanish. This gives integral
coefficients for the Drinfeld current presentation at every parameter.
-/

@[expose] public section

noncomputable section
namespace CatLib.QuantumGroup

variable {k : Type*} [CommRing k] (q : kˣ)

/-- A symmetric quantum integer with its Laurent-polynomial values at both signs of one. -/
def integralQuantumInteger (n : ℤ) : k :=
  (n.sign : k) * quantumChoose q n.natAbs 1

theorem integralQuantumInteger_natCast (n : ℕ) :
    integralQuantumInteger q n = quantumChoose q n 1 := by
  simp only [integralQuantumInteger, Int.natAbs_natCast]
  cases n <;> simp [quantumChoose, Int.sign]

theorem integralQuantumInteger_neg (n : ℤ) :
    integralQuantumInteger q (-n) = - integralQuantumInteger q n := by
  simp [integralQuantumInteger, Int.sign_neg]

/-- The Laurent polynomial of the integral quantum integer. -/
theorem integralQuantumInteger_eq_sum (n : ℤ) :
    integralQuantumInteger q n = (n.sign : k) *
      ∑ r ∈ Finset.range n.natAbs, weight q ((n.natAbs : ℤ) - 1 - 2 * r) := by
  unfold integralQuantumInteger
  congr 1
  generalize n.natAbs = m
  induction m with
  | zero => simp [quantumChoose]
  | succ m ih =>
    rw [quantumChoose_succ, ih, quantumChoose_zero, Finset.sum_range_succ', Finset.mul_sum]
    simp only [Nat.cast_zero, Nat.cast_succ, sub_zero, zero_add, mul_one, mul_zero, add_sub_cancel_right]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [← weight_add]; congr 1; ring

/-- Pascal recurrence with all exponents reversed. -/
theorem quantumChoose_succ_flip (n r : ℕ) :
    quantumChoose q (n + 1) (r + 1) =
      weight q (r + 1 : ℤ) * quantumChoose q n (r + 1) +
      weight q (-((n : ℤ) - r)) * quantumChoose q n r := by
  induction n generalizing r with
  | zero =>
    cases r with
    | zero => simp [quantumChoose]
    | succ r => simp [quantumChoose]
  | succ n ih =>
    conv_lhs => rw [quantumChoose_succ, ih r]
    cases r with
    | zero =>
      simp only [quantumChoose_zero, Nat.cast_zero, sub_zero, zero_add, mul_one]
      rw [quantumChoose_succ]
      simp only [quantumChoose_zero, Nat.cast_zero, sub_zero, zero_add, mul_one, mul_add,
        ← mul_assoc, ← weight_add, neg_add_cancel, add_neg_cancel, weight_zero, one_mul,
        Nat.cast_succ]
      rw [show -(1 : ℤ) + -(n : ℤ) = -(n + 1 : ℤ) by ring,
        show (1 : ℤ) + n = (n : ℤ) + 1 by ring]
      ring
    | succ r =>
      nth_rw 1 [ih r]
      rw [quantumChoose_succ, quantumChoose_succ]
      simp only [mul_add, ← mul_assoc, ← weight_add, Nat.cast_succ]
      ring_nf

/-- Reflection symmetry without a nonvanishing assumption. -/
theorem quantumChoose_symm {n r : ℕ} (h : r ≤ n) :
    quantumChoose q n (n - r) = quantumChoose q n r := by
  induction n generalizing r with
  | zero => simp [Nat.eq_zero_of_le_zero h]
  | succ n ih =>
    cases r with
    | zero => simp
    | succ r =>
      by_cases e : r = n
      · simp [e]
      have hr : r < n := by omega
      obtain ⟨m, rfl⟩ : ∃ m, n = r + 1 + m := ⟨n - (r + 1), by omega⟩
      have i₁ := ih (r := r) (by omega)
      have i₂ := ih (r := r + 1) (by omega)
      rw [show r + 1 + m - r = m + 1 by omega] at i₁
      rw [show r + 1 + m - (r + 1) = m by omega] at i₂
      rw [show r + 1 + m + 1 - (r + 1) = m + 1 by omega,
        quantumChoose_succ_flip, quantumChoose_succ, i₁, i₂]
      push_cast
      ring_nf

theorem map_weight {R : Type*} [CommRing R] (f : k →+* R) (a : ℤ) :
    f (weight q a) = weight (Units.map (f : k →* R) q) a := by
  unfold weight
  rw [← map_zpow]
  rfl

/-- Balanced binomials commute with change of scalars. -/
theorem map_quantumChoose {R : Type*} [CommRing R] (f : k →+* R) (n r : ℕ) :
    f (quantumChoose q n r) = quantumChoose (Units.map (f : k →* R) q) n r := by
  induction n generalizing r with
  | zero => cases r <;> simp [quantumChoose]
  | succ n ih =>
    cases r with
    | zero => simp
    | succ r => rw [quantumChoose_succ, quantumChoose_succ, map_add, map_mul, map_mul,
        ih, ih, map_weight, map_weight]

/-- Multiplication by the quantum denominator, including at roots of unity. -/
theorem sub_inv_mul_integralQuantumInteger (n : ℤ) :
    ((q : k) - ((q⁻¹ : kˣ) : k)) * integralQuantumInteger q n =
      ((q ^ n : kˣ) : k) - ((q ^ (-n) : kˣ) : k) := by
  have h (m : ℕ) : ((q : k) - ((q⁻¹ : kˣ) : k)) * integralQuantumInteger q m =
      weight q m - weight q (-m) := by
    rw [integralQuantumInteger_natCast]
    induction m with
    | zero => simp [quantumChoose]
    | succ m ih =>
      have u : weight q 1 = (q : k) := by simp [weight]
      have v : weight q (-1) = ((q⁻¹ : kˣ) : k) := by simp [weight]
      rw [quantumChoose_succ, Nat.cast_zero, quantumChoose_zero, sub_zero, zero_add,
        mul_one, Nat.cast_succ, neg_add, weight_add, weight_add, u, v]
      rw [mul_add, mul_left_comm _ ((q⁻¹ : kˣ) : k), ih]
      ring
  obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
  · exact h m
  · rw [integralQuantumInteger_neg, mul_neg, h, neg_sub, neg_neg]
    rfl

end CatLib.QuantumGroup
