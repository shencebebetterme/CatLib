/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-12 21:36:23 +08:00
-/
module

public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.Data.Nat.GCD.BigOperators

/-! # A single cyclotomic factor controls the p-part of the order of PSL

If the order of q modulo p is d and d ≤ n < 2d, the only multiple of d
in the range 1 through n is d itself. Thus precisely one factor in the
general linear group order can contribute to the p-part. Passing to the
special linear subgroup and then its central quotient gives the bound.
-/

public section
namespace CatLib.PSLPrime

open Matrix Subgroup
open scoped MatrixGroups

/-- Isolate the unique factor in the general linear group order divisible
by a prime for which the field cardinality has order d. -/
theorem gl_order_factor {F : Type*} [Field F] [Finite F] {n d p : ℕ}
    (hd : 1 < d) (lower : d ≤ n) (upper : n < 2*d) (hp : p.Prime)
    (cop : ¬ p ∣ Nat.card F)
    (ord : ∀ i : ℕ, p ∣ Nat.card F ^ i - 1 ↔ d ∣ i) :
    ∃ m : ℕ, ¬ p ∣ m ∧ Nat.card (GL (Fin n) F) = m * (Nat.card F ^ d - 1) := by
  let := Fintype.ofFinite F
  let q := Nat.card F
  let j : Fin n := ⟨n - d, by omega⟩
  let f (i : Fin n) := q ^ n - q ^ i.val
  have split (i : Fin n) : f i = q ^ i.val * (q ^ (n - i.val) - 1) := by
    rw [Nat.mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le i.isLt.le]
  have prime (i : ℕ) : ¬ p ∣ q ^ i := hp.coprime_iff_not_dvd.mp
    ((hp.coprime_iff_not_dvd.mpr cop).pow_right i)
  refine ⟨(∏ i ∈ Finset.univ.erase j, f i) * q ^ j.val, ?_, ?_⟩
  · apply hp.not_dvd_mul _ (prime _)
    apply hp.coprime_iff_not_dvd.mp
    refine Nat.coprime_prod_right_iff.mpr fun i hi => hp.coprime_iff_not_dvd.mpr ?_
    rw [split i]
    apply hp.not_dvd_mul (prime _)
    intro dv
    obtain ⟨t, ht⟩ := (ord (n - i.val)).mp dv
    have one : t = 1 := by
      by_cases h : 2 ≤ t
      · have two := Nat.mul_le_mul_left d h
        omega
      have nz : t ≠ 0 := by
        rintro rfl
        rw [mul_zero] at ht
        omega
      omega
    rw [one, mul_one] at ht
    exact (Finset.mem_erase.mp hi).1 (Fin.ext (show i.val = n - d by omega))
  · have card : Nat.card (GL (Fin n) F) = ∏ i : Fin n, f i := by
      simp only [f, q, Matrix.card_GL_field, Nat.card_eq_fintype_card]
    rw [card, ← Finset.prod_erase_mul _ f (Finset.mem_univ j), split j,
      show n - j.val = d from Nat.sub_sub_self lower, mul_assoc]

/-- The p-part of the order of PSL(n,F) divides qᵈ − 1. -/
theorem order_bound_of_le {F : Type*} [Field F] [Finite F] {n d p : ℕ}
    (hd : 1 < d) (lower : d ≤ n) (upper : n < 2*d) (hp : p.Prime)
    (cop : ¬ p ∣ Nat.card F)
    (ord : ∀ i : ℕ, p ∣ Nat.card F ^ i - 1 ↔ d ∣ i) :
    ∃ m : ℕ, ¬ p ∣ m ∧ Nat.card PSL(n, F) ∣ m * (Nat.card F ^ d - 1) := by
  obtain ⟨m, hm, eq⟩ := gl_order_factor hd lower upper hp cop ord
  have : NeZero n := ⟨by omega⟩
  have sl : Nat.card SL(n, F) ∣ Nat.card (GL (Fin n) F) :=
    ⟨Nat.card Fˣ, Matrix.card_SL_mul_card_units.symm⟩
  refine ⟨m, hm, ?_⟩
  rw [← eq]
  exact (card_quotient_dvd_card (center SL(n, F))).trans sl

/-- Specialization to a proper subspace, as used by the affine construction. -/
theorem order_bound {F : Type*} [Field F] [Finite F] {n d p : ℕ}
    (hd : 1 < d) (lower : d < n) (upper : n < 2*d) (hp : p.Prime)
    (cop : ¬ p ∣ Nat.card F)
    (ord : ∀ i : ℕ, p ∣ Nat.card F ^ i - 1 ↔ d ∣ i) :
    ∃ m : ℕ, ¬ p ∣ m ∧ Nat.card PSL(n, F) ∣ m * (Nat.card F ^ d - 1) :=
  order_bound_of_le hd lower.le upper hp cop ord

end CatLib.PSLPrime
