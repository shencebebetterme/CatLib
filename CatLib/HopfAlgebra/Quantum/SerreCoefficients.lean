/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 13:49:23 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.Serre
public import CatLib.HopfAlgebra.Coalgebra

/-! # Symmetric Gaussian binomial coefficients

The Pascal recurrence defines the coefficient even if a quantum factorial
vanishes. Multiplying through by the two factorials gives the ordinary
factorial identity without imposing nonvanishing hypotheses.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup
set_option backward.isDefEq.respectTransparency false

section Gaussian
variable {k : Type*} [CommRing k] (q : kˣ)

/-- The symmetric Gaussian binomial, by its integral recurrence. -/
def quantumChoose : ℕ → ℕ → k
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, r + 1 => weight q (-(r + 1 : ℤ)) * quantumChoose n (r + 1) +
      weight q ((n : ℤ) - r) * quantumChoose n r

@[simp] theorem quantumChoose_zero (n : ℕ) : quantumChoose q n 0 = 1 := by
  cases n <;> rfl

theorem quantumChoose_succ (n r : ℕ) :
    quantumChoose q (n + 1) (r + 1) =
      weight q (-(r + 1 : ℤ)) * quantumChoose q n (r + 1) +
      weight q ((n : ℤ) - r) * quantumChoose q n r := rfl

theorem quantumChoose_eq_zero {n r : ℕ} (h : n < r) : quantumChoose q n r = 0 := by
  induction n generalizing r with
  | zero => cases r with
    | zero => omega
    | succ _ => rfl
  | succ n ih =>
    cases r with
    | zero => omega
    | succ r => rw [quantumChoose_succ, ih (by omega), ih (by omega), mul_zero, mul_zero, zero_add]

@[simp] theorem quantumChoose_self (n : ℕ) : quantumChoose q n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [quantumChoose_succ, quantumChoose_eq_zero q (Nat.lt_succ_self n), ih]

end Gaussian

variable {k R : Type*} [Field k] [Ring R] [Algebra k R]

variable (q : kˣ)

theorem weight_eq (a : ℤ) : weight q a = (q : k) ^ a :=
  Units.val_zpow_eq_zpow_val _ _

theorem quantumInteger_add (a b : ℤ) :
    quantumInteger k q (a + b) =
      weight q (-b) * quantumInteger k q a + weight q a * quantumInteger k q b := by
  simp only [quantumInteger, ← weight_eq, ← mul_div_assoc, ← add_div, mul_sub,
    ← weight_add, show -b + -a = -(a + b) by ring, show -b + a = a + -b by ring]
  ring

/-- Factorial of the symmetric quantum integers of EGNO Definition 5.6.4. -/
def quantumFactorial : ℕ → k
  | 0 => 1
  | n + 1 => quantumFactorial n * quantumInteger k q (n + 1 : ℕ)

@[simp] theorem quantumFactorial_zero : quantumFactorial q 0 = 1 := rfl

theorem quantumFactorial_succ (n : ℕ) :
    quantumFactorial q (n + 1) = quantumFactorial q n * quantumInteger k q (n + 1 : ℕ) := rfl

/-- Factorial identity valid also at roots of unity. -/
theorem quantumChoose_mul_factorials (n r : ℕ) (hr : r ≤ n) :
    quantumChoose q n r * (quantumFactorial q r * quantumFactorial q (n - r)) =
      quantumFactorial q n := by
  induction n generalizing r with
  | zero =>
    obtain rfl : r = 0 := by omega
    simp
  | succ n ih =>
    cases r with
    | zero => simp
    | succ r =>
      by_cases h : r = n
      · subst r; simp
      have hn : r + 1 ≤ n := by omega
      have eq : quantumInteger k q (n + 1 : ℕ) =
          weight q (-(r + 1 : ℤ)) * quantumInteger k q (n - r : ℕ) +
          weight q ((n : ℤ) - r) * quantumInteger k q (r + 1 : ℕ) := by
        simpa only [show (n : ℤ) - r + (r + 1 : ℤ) = (n : ℤ) + 1 by ring,
          Nat.cast_add, Nat.cast_one, Nat.cast_sub (show r ≤ n by omega)]
          using quantumInteger_add q (n - r : ℕ) (r + 1 : ℕ)
      have fac : quantumFactorial q (n - r) =
          quantumFactorial q (n - (r + 1)) * quantumInteger k q (n - r : ℕ) := by
        rw [show n - r = n - (r + 1) + 1 by omega, quantumFactorial_succ]
      rw [quantumChoose_succ, Nat.succ_sub_succ_eq_sub, quantumFactorial_succ q n, eq]
      calc
        _ = weight q (-(r + 1 : ℤ)) *
              (quantumChoose q n (r + 1) *
              (quantumFactorial q (r + 1) * quantumFactorial q (n - (r + 1)))) *
              quantumInteger k q (n - r : ℕ) +
            weight q ((n : ℤ) - r) *
              (quantumChoose q n r * (quantumFactorial q r * quantumFactorial q (n - r))) *
              quantumInteger k q (r + 1 : ℕ) := by
                rw [fac, quantumFactorial_succ q r]
                ring
        _ = _ := by rw [ih _ hn, ih _ (by omega)]; ring

/-- At the symmetric string endpoint the extra parameter power is one. -/
def stringCoeff (a : ℤ) (n r : ℕ) : k :=
  (-1 : k) ^ r * weight q ((r : ℤ) * (a + n - 1)) * quantumChoose q n r

@[simp] theorem stringCoeff_zero (a : ℤ) (n : ℕ) : stringCoeff q a n 0 = 1 := by
  simp [stringCoeff]

theorem stringCoeff_succ (a : ℤ) (n r : ℕ) :
    stringCoeff q a (n + 1) (r + 1) =
      stringCoeff q a n (r + 1) - weight q (a + 2 * n) * stringCoeff q a n r := by
  unfold stringCoeff
  rw [quantumChoose_succ]
  push_cast
  have h₁ : weight q (((r : ℤ) + 1) * (a + (n + 1) - 1)) * weight q (-(r + 1 : ℤ)) =
      weight q (((r : ℤ) + 1) * (a + n - 1)) := by
    rw [← weight_add]; congr 1; ring
  have h₂ : weight q (((r : ℤ) + 1) * (a + (n + 1) - 1)) * weight q ((n : ℤ) - r) =
      weight q (a + 2 * n) * weight q ((r : ℤ) * (a + n - 1)) := by
    rw [← weight_add, ← weight_add]; congr 1; ring
  rw [mul_add, mul_assoc ((-1 : k) ^ (r + 1)), ← mul_assoc _ _ (quantumChoose q n (r + 1)),
    h₁, mul_assoc ((-1 : k) ^ (r + 1)) (weight q _) (_ * quantumChoose q n r),
    ← mul_assoc _ _ (quantumChoose q n r), h₂, pow_succ]
  ring

end CatLib.QuantumGroup
