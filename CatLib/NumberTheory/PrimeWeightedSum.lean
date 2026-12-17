/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 05:05:47 +08:00
-/
module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Tactic

/-! # A prime divisibility obstruction for a sum of algebraic integers -/

@[expose] public section
noncomputable section
namespace CatLib

/-- If the distinguished term of a zero sum is one, then for every
prime some other term is nonzero with multiplicity prime to that prime. -/
theorem exists_prime_to_weight_of_sum_zero {ι k : Type*} [Fintype ι] [Field k] [CharZero k]
    (p : ℕ) (hp : p.Prime) (u : ι) (d : ι → ℕ) (x : ι → k)
    (int : ∀ i, IsIntegral ℤ (x i)) (vac : (d u : k) * x u = 1)
    (hs : ∑ i, (d i : k) * x i = 0) : ∃ i, i ≠ u ∧ ¬ p ∣ d i ∧ x i ≠ 0 := by
  classical
  by_contra! no
  let s := Finset.univ.erase u
  have eq (i) (hi : i ∈ s) : (p : k) * ((d i / p : ℕ) : k) * x i = d i * x i := by
    by_cases dv : p ∣ d i
    · rw [← Nat.cast_mul,Nat.mul_div_cancel' dv]
    · rw [no _ (Finset.mem_erase.mp hi).1 dv,mul_zero,mul_zero]
  let b := ∑ i ∈ s, ((d i / p : ℕ) : k) * x i
  have integral : IsIntegral ℤ b := IsIntegral.sum _ fun i _ =>
    (isIntegral_natCast _).mul (int i)
  have pb : (p : k) * b + 1 = 0 := by
    change _ * (∑ i ∈ s, _) + 1 = 0
    rw [Finset.mul_sum, Finset.sum_congr rfl fun i h => (mul_assoc ..).symm.trans (eq i h), ←vac,
      Finset.sum_erase_add _ _ (Finset.mem_univ u)]
    exact hs
  have np : (p : k) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have inv : IsIntegral ℤ ((p : k)⁻¹) := by
    have neg : (p : k)⁻¹ = -b := by field_simp; linear_combination pb
    rw [neg]; exact integral.neg
  have rat : IsIntegral ℤ ((p : ℚ)⁻¹) := (isIntegral_algebraMap_iff (B := k)).mp (by simpa using inv)
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp rat
  have bad : (z : ℤ) * p = 1 := by
    have h : (z : ℚ) * p = 1 := by
      change (z : ℚ) = _ at hz
      rw [hz,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero)]
    exact_mod_cast h
  have dv : (p : ℤ) ∣ 1 := ⟨z,by simpa [mul_comm] using bad.symm⟩
  exact hp.not_dvd_one (by exact_mod_cast dv)

end CatLib
