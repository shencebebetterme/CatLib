/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 19:35:30 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.DividedPowerCoefficients

/-! # Coefficients of opposite root-string commutators

For two strings of lengths `s+d` and `s`, the coefficient is propagated
along either coordinate. On the diagonal it is the product of the two
quantum factorials times the scalar needed to normalize the root vectors.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig.RootString
set_option backward.isDefEq.respectTransparency false
variable {k ι : Type} [Field k] (D : Datum k ι) (i j : ι)
local notation "q" => (Datum.param D i)
local notation "m" => D.mult i j
local notation "W" => weight q
local notation "Q" => quantumInteger k q

theorem integer_step (u v : ℤ) :
    Q (u+1) * Q v = Q u * Q (v+1) + Q (-u+v) := by
  rw [add_comm u, add_comm v, quantumInteger_add, quantumInteger_add,
    quantumInteger_add, quantumInteger_one, quantumInteger_neg]
  ring

def lowering (r : ℕ) : k := -(Q (r+1 : ℕ) * Q ((m : ℤ)-r))

theorem lowering_step (r : ℕ) :
    lowering D i j (r+1) = lowering D i j r - Q ((m : ℤ)-2*(r+1)) := by
  unfold lowering
  rw [Nat.cast_succ (r+1), integer_step,
    show (m : ℤ) - ↑(r+1 : ℕ) + 1 = m - r by omega,
    show -(↑(r+1 : ℕ) : ℤ) + ((m : ℤ)-↑(r+1 : ℕ)) = m-2*(r+1) by omega, neg_add,
    sub_eq_add_neg (-(Q _ * Q _))]

def initial : ℕ → k
  | 0 => -D.coeff j
  | d+1 => (1 - W (2*((m : ℤ)-d))) * initial d

def factor (r : ℕ) : k := lowering D i j r * W ((m : ℤ)-2*r)

def scalar : ℕ → ℕ → k
  | 0, d => initial D i j d
  | s+1, d => factor D i j (s+d) * scalar s d

theorem scalar_zero : scalar D i j 0 0 = -D.coeff j := rfl

theorem scalar_initial (d : ℕ) :
    scalar D i j 0 (d+1) = (1 - W (2*((m : ℤ)-d))) * scalar D i j 0 d := rfl

theorem scalar_step (s d : ℕ) :
    scalar D i j (s+1) d = lowering D i j (s+d) * W ((m : ℤ)-2*(s+d)) *
      scalar D i j s d := by
  rw [scalar, factor, Nat.cast_add]

theorem scalar_slide (s d : ℕ) :
    scalar D i j s (d+1) * Q (d+1 : ℕ) * D.coeff i =
      scalar D i j (s+1) d * W d := by
  induction s with
  | zero =>
    have e : (1 - W (2*((m : ℤ)-d))) * D.coeff i =
        -Q (m-d : ℤ) * W (m-d : ℤ) := by
      rw [quantumInteger, ← weight_eq, ← weight_eq, div_eq_mul_inv, Datum.coeff,
        two_mul, weight_add]
      have h := (weight_add q (-(m-d : ℤ)) (m-d)).symm
      rw [neg_add_cancel, weight_zero] at h
      linear_combination -((q : k) - (q : k)⁻¹)⁻¹ * h
    rw [scalar_initial, scalar_step, lowering, zero_add, Nat.cast_zero, zero_add]
    have h := (weight_add q ((m : ℤ)-2*d) d).symm
    rw [show (m : ℤ)-2*d+d = m-d by ring] at h
    linear_combination scalar D i j 0 d * Q (d+1 : ℕ) * e +
      Q (d+1 : ℕ) * Q (m-d : ℤ) * scalar D i j 0 d * h
  | succ s ih =>
    rw [scalar.eq_2 D i j (d+1) s, scalar.eq_2 D i j d (s+1), show s+1+d = s+(d+1) by omega,
      mul_assoc (factor _ _ _ _), mul_assoc (factor _ _ _ _), ih, mul_assoc]

theorem diagonal (s : ℕ) (hs : s ≤ m) :
    scalar D i j s 0 * quantumFactorial q (m-s) =
      -D.coeff j * (-1)^s * W ((s : ℤ)*(m-s+1)) *
        quantumFactorial q s * quantumFactorial q m := by
  induction s with
  | zero => simp [scalar_zero]
  | succ s ih =>
    have e := ih (by omega)
    rw [show m-s = m-(s+1)+1 by omega, quantumFactorial_succ,
      show (↑(m-(s+1)+1 : ℕ) : ℤ) = m-s by omega] at e
    rw [scalar_step, add_zero, Nat.cast_zero, add_zero, lowering, quantumFactorial_succ q s,
      pow_succ, Nat.cast_succ s,
      show ((s : ℤ)+1)*(m-(s+1)+1) = (m-2*s) + s*(m-s+1) by ring, weight_add]
    linear_combination -Q (s+1 : ℤ) * W ((m : ℤ)-2*s) * e

theorem scalar_top :
    scalar D i j m 0 = -D.coeff j * (-1)^m * W m *
        quantumFactorial q m * quantumFactorial q m := by
  simpa using diagonal D i j m le_rfl

end CatLib.QuantumGroup.Lusztig.RootString
