/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-14 18:19:55 +08:00
-/
module

public import CatLib.HopfAlgebra.Quantum.DividedPowerPlane
public import Mathlib.RingTheory.PowerSeries.Basic

/-! # Formal intertwining for a pair of quantum planes

A central formal variable records the number of torus-carrying slots.
The recurrence for a single generator yields exact equality of formal
series. Taking normalized powers then extracting one coefficient gives
finite identities with no cutoff or convergence hypothesis.
-/

@[expose] public section
noncomputable section
namespace CatLib.QuantumGroup.Lusztig.RootFactor
open PowerSeries Finset
set_option backward.isDefEq.respectTransparency false
variable {k R : Type*} [Field k] [Ring R] [Algebra k R]

private theorem mono_pow (x : R) (d n : ℕ) :
    (monomial d x) ^ n = monomial (n*d) (x^n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, monomial_mul_monomial, pow_succ, Nat.succ_mul]

private theorem mono_smul (c : k) (x : R) (d : ℕ) :
    c • monomial d x = monomial d (c • x) := by
  apply PowerSeries.ext
  intro n
  rw [coeff_smul, coeff_monomial, coeff_monomial]
  split <;> simp

private theorem mono_shift (x : R) (d : ℕ) : monomial d x = C x * X ^ d := by
  apply PowerSeries.ext
  intro n
  rw [coeff_monomial, coeff_C_mul_X_pow]

variable (q : kˣ) (hq : ∀ m, quantumFactorial q m ≠ 0)

include hq in
private theorem plane_series (x y : R) (h : y*x = weight q (-2) • (x*y)) (d e a : ℕ) :
    normalizedPower q (monomial d x + monomial e y) a =
      ∑ r ∈ range (a+1), monomial (r*d + (a-r)*e)
        (weight q (-(r : ℤ) * ((a-r : ℕ) : ℤ)) •
          (normalizedPower q x r * normalizedPower q y (a-r))) := by
  have h' : monomial e y * monomial d x =
      weight q (-2) • (monomial d x * monomial e y) := by
    rw [monomial_mul_monomial, monomial_mul_monomial, h, mono_smul, add_comm]
  have hx (z : PowerSeries R) (n : ℕ) :
      quantumFactorial q n • normalizedPower q z n = z ^ n :=
    smul_inv_smul₀ (hq _) _
  rw [normalizedPower, QuantumPlane.pow_eq_dividedSum _ _ _ h' (hx _) (hx _),
    inv_smul_smul₀ (hq _), dividedSum]
  refine sum_congr rfl fun r hr => ?_
  rw [Nat.cast_sub (Nat.le_of_lt_succ (mem_range.mp hr))]
  simp only [normalizedPower, mono_pow, mono_smul, monomial_mul_monomial]

include hq in
private theorem plane_reversed (x y : R) (h : y*x = weight q (-2) • (x*y)) (a : ℕ) :
    normalizedPower q (monomial 0 x + monomial 1 y) a =
      ∑ r ∈ range (a+1), monomial r (weight q (-(r : ℤ) * ((a-r : ℕ) : ℤ)) •
        (normalizedPower q x (a-r) * normalizedPower q y r)) := by
  rw [plane_series q hq x y h, ← sum_range_reflect]
  refine sum_congr rfl fun r hr => ?_
  rw [mem_range] at hr
  simp only [Nat.add_sub_cancel, Nat.mul_zero, Nat.mul_one, Nat.zero_add,
    show a-(a-r) = r by omega, neg_mul, mul_comm ((a-r : ℕ) : ℤ)]

variable (T : ℕ → R) (A B L : R)

private theorem generator_series (h₀ : T 0 = 1)
    (step : ∀ n, T n * A - B * T n = L * T (n+1) - T (n+1) * L) :
    SemiconjBy (PowerSeries.mk T) (monomial 1 A + monomial 0 L)
      (monomial 0 L + monomial 1 B) := by
  rw [SemiconjBy, monomial_zero_eq_C_apply, mono_shift, mono_shift B, pow_one,
    mul_add, add_mul, ← mul_assoc, mul_assoc (C B)]
  apply PowerSeries.ext
  intro n
  cases n with
  | zero => simp [h₀]
  | succ n =>
    simp only [map_add, coeff_succ_mul_X, coeff_C_mul, coeff_mul_C, coeff_succ_X_mul, coeff_mk]
    rw [← sub_add_cancel (T n * A) (B * T n), step n, add_right_comm, sub_add_cancel]

private theorem coeff_right_sum (f : ℕ → R) (a n : ℕ) :
    coeff n (PowerSeries.mk T * ∑ r ∈ range (a+1), monomial r (f r)) =
      ∑ r ∈ range (min a n + 1), T (n-r) * f r := by
  rw [Finset.mul_sum, map_sum]
  have h : range (min a n + 1) ⊆ range (a+1) := range_mono (by omega)
  rw [← sum_subset h (by
    intro r hr hn
    rw [mem_range] at hr hn
    rw [mono_shift, ← mul_assoc, coeff_mul_X_pow', ite_eq_right (by omega)])]
  refine sum_congr rfl fun r hr => ?_
  rw [mem_range] at hr
  rw [mono_shift, ← mul_assoc, coeff_mul_X_pow', ite_eq_left (by omega), coeff_mul_C, coeff_mk]

private theorem coeff_left_sum (f : ℕ → R) (a n : ℕ) :
    coeff n ((∑ r ∈ range (a+1), monomial r (f r)) * PowerSeries.mk T) =
      ∑ r ∈ range (min a n + 1), f r * T (n-r) := by
  rw [Finset.sum_mul, map_sum]
  have h : range (min a n + 1) ⊆ range (a+1) := range_mono (by omega)
  rw [← sum_subset h (by
    intro r hr hn
    rw [mem_range] at hr hn
    rw [mono_shift, mul_assoc, coeff_C_mul, coeff_X_pow_mul', ite_eq_right (by omega), mul_zero])]
  refine sum_congr rfl fun r hr => ?_
  rw [mem_range] at hr
  rw [mono_shift, mul_assoc, coeff_C_mul, coeff_X_pow_mul', ite_eq_left (by omega), coeff_mk]

include hq in
/-- Coefficient of degree `n` in the intertwining relation for divided order `a`. -/
theorem plane_intertwining (h₀ : T 0 = 1)
    (hA : L*A = weight q (-2) • (A*L)) (hB : B*L = weight q (-2) • (L*B))
    (step : ∀ n, T n * A - B * T n = L * T (n+1) - T (n+1) * L) (a n : ℕ) :
    ∑ r ∈ range (min a n + 1), T (n-r) *
      (weight q (-(r : ℤ) * ((a-r : ℕ) : ℤ)) •
        (normalizedPower q A r * normalizedPower q L (a-r))) =
    ∑ r ∈ range (min a n + 1), (weight q (-(r : ℤ) * ((a-r : ℕ) : ℤ)) •
        (normalizedPower q L (a-r) * normalizedPower q B r)) * T (n-r) := by
  have h : PowerSeries.mk T * normalizedPower q (monomial 1 A + monomial 0 L) a =
      normalizedPower q (monomial 0 L + monomial 1 B) a * PowerSeries.mk T := by
    rw [normalizedPower, normalizedPower, mul_smul_comm, smul_mul_assoc,
      ((generator_series T A B L h₀ step).pow_right a).eq]
  rw [plane_series q hq A L hA, plane_reversed q hq L B hB] at h
  simp only [Nat.mul_one, Nat.mul_zero, Nat.add_zero] at h
  have e := congrArg (coeff n) h
  rw [coeff_right_sum, coeff_left_sum] at e
  exact e

end CatLib.QuantumGroup.Lusztig.RootFactor
