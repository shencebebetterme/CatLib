/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-30 00:29:43 +08:00
-/
module

public import CatLib.Models.SlTwo.BracketParameter
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # The parameter of the odd-level even part

The outward ratios on a tadpole determine quantum integers via partial
products. The loop identifies the two middle integers. This forces the
parameter itself to have order `2*r+3`, including when this order is
composite. No pivotal structure or positivity assumption is used.
-/

@[expose] public section
namespace CatLib.SlTwo.Tadpole
open Finset

variable {K : Type*} [Field K] {r : ℕ}

private theorem geom_odd (z : K) (n : ℕ) :
    ∑ i ∈ range (2*n+3), z ^ i =
      z * ∑ i ∈ range (n+1), (z ^ 2) ^ i + ∑ i ∈ range (n+2), (z ^ 2) ^ i := by
  induction n with
  | zero =>
    simp only [Nat.mul_zero, Nat.zero_add, sum_range_succ, range_zero, sum_empty,
      pow_zero, pow_one]
    ring
  | succ n ih =>
    rw [show 2*(n+1)+3 = 2*n+3+1+1 by omega, sum_range_succ, sum_range_succ, ih,
      sum_range_succ (n := n+2), sum_range_succ (n := n+1),
      ← pow_mul, ← pow_mul, show 2*(n+2) = 2*n+3+1 by omega,
      show 2*n+3 = 2*(n+1)+1 by omega, pow_succ z (2*(n+1))]
    ring

theorem loop_sq_ne_one (hr : 0 < r) (x : ℕ → K) {δ : K}
    (nz : ∀ n, x n ≠ 0) (start : x 0 = δ)
    (rec : ∀ n < r, (x n)⁻¹ + x (n+1) = δ) : δ ^ 2 ≠ 1 := by
  intro h
  have eq := rec 0 hr
  rw [start, show δ⁻¹ = δ from inv_eq_of_mul_eq_one_right (by rwa [← sq])] at eq
  exact nz 1 (add_left_cancel (eq.trans (add_zero δ).symm))

variable [CharZero K]

/-- A path with nonzero ratios and a final loop forces the precise odd order. -/
theorem primitive_of_ratios (x : ℕ → K) {δ z : K}
    (nz : ∀ n, x n ≠ 0) (start : x 0 = δ)
    (rec : ∀ n < r, (x n)⁻¹ + x (n+1) = δ) (last : x r = 1)
    (hz : z ≠ 0) (loop : δ = -z - z⁻¹) : IsPrimitiveRoot z (2*r+3) := by
  let d (n : ℕ) := ∏ i ∈ range n, x i
  have ds (n : ℕ) : d (n+1) = d n * x n := prod_range_succ _ _
  have init : d 1 = δ := by simp [d,start]
  have recurrence (n : ℕ) (hn : n < r) : d 1 * d (n+1) = d n + d (n+2) := by
    rw [ds (n+1), ds n, init, ← rec n hn]
    field_simp [nz n]
  have form (n : ℕ) (h : n ≤ r+1) :
      (-z) ^ n * d n = ∑ i ∈ range (n+1), (z ^ 2) ^ i := by
    simpa only [neg_sq] using dimension_geom_sum (neg_ne_zero.mpr hz)
      (by simp [d]) (by rw [init,loop,inv_neg,sub_eq_add_neg]) recurrence n h
  have zero : ∑ i ∈ range (2*r+3), z ^ i = 0 := by
    rw [geom_odd, ← form r (by omega), ← form (r+1) le_rfl, ds r,last,pow_succ]
    ring
  have pow : z ^ (2*r+3) = 1 := by
    apply sub_eq_zero.mp
    rw [← geom_sum_mul,zero,zero_mul]
  have ne : z ^ 2 ≠ 1 := by
    intro e
    rw [show 2*r+3 = 2*(r+1)+1 by omega,pow_succ,pow_mul,e,one_pow,one_mul] at pow
    simp [pow] at zero
    have : 2*r+3 = 0 := by exact_mod_cast zero
    omega
  have short (m : ℕ) (p : 0 < m) (h : m ≤ r+1) : z ^ m ≠ 1 := by
    cases m with
    | zero => omega
    | succ n =>
      intro e
      have q := geom_sum_mul (z ^ 2) (n+1)
      rw [← pow_mul, Nat.mul_comm, pow_mul,e,one_pow,sub_self, ← form n (by omega)] at q
      have dn : d n ≠ 0 := prod_ne_zero_iff.mpr fun i _ => nz i
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr hz)) dn)
        (sub_ne_zero.mpr ne) q
  refine IsPrimitiveRoot.mk_of_lt _ (by omega) pow ?_
  intro m p h e
  by_cases a : m ≤ r+1
  · exact short m p a e
  apply short (2*r+3-m) (by omega) (by omega)
  rw [show 2*r+3 = (2*r+3-m)+m by omega,pow_add,e,mul_one] at pow
  exact pow

theorem exists_parameter [IsAlgClosed K] (x : ℕ → K) {δ : K}
    (nz : ∀ n, x n ≠ 0) (start : x 0 = δ)
    (rec : ∀ n < r, (x n)⁻¹ + x (n+1) = δ) (last : x r = 1) :
    ∃ z : K, IsPrimitiveRoot z (2*r+3) ∧ δ = -z - z⁻¹ := by
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (discrim 1 δ 1) (by decide : 0 < 2)
  obtain ⟨z,h⟩ := exists_quadratic_eq_zero (one_ne_zero (α := K))
    (b := δ) (c := 1) ⟨s,by rwa [← sq,eq_comm]⟩
  have hz : z ≠ 0 := by rintro rfl; simp at h
  have e : δ = -z - z⁻¹ := by field_simp; linear_combination h
  exact ⟨z,primitive_of_ratios x nz start rec last hz e,e⟩

end CatLib.SlTwo.Tadpole
