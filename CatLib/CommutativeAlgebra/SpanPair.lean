/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.RingTheory.Ideal.Basic
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.Tactic.Ring

/-! # Divisibility via two-generator ideals
-/

@[expose] public section
noncomputable section
namespace CatLib

open Polynomial

/-- If `x ∈ (a, g)` then `x ^ (s + j) ∈ (a ^ s, g ^ j)`. -/
theorem pow_add_mem_span_pair {R : Type*} [CommRing R] {x a g : R} (h : x ∈ Ideal.span {a, g})
    (s j : ℕ) : x ^ (s + j) ∈ Ideal.span {a ^ s, g ^ j} := by
  obtain ⟨u, v, rfl⟩ := Ideal.mem_span_pair.mp h
  refine Ideal.add_pow_mem_of_pow_mem_of_le _ (m := s) (n := j) ?_ ?_ (by omega)
  · rw [mul_pow]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  · rw [mul_pow]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))

/-- If `u i ∈ (c i, g)` for all `i` then `∏ u i ∈ (∏ c i, g)`. -/
theorem prod_mem_span_pair {R ι : Type*} [CommRing R] {g : R} (T : Finset ι) (u c : ι → R)
    (h : ∀ i ∈ T, u i ∈ Ideal.span {c i, g}) :
    ∏ i ∈ T, u i ∈ Ideal.span {∏ i ∈ T, c i, g} := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using Ideal.subset_span (Set.mem_insert (1 : R) {g})
  | insert a T ha ih =>
    obtain ⟨x, y, hxy⟩ := Ideal.mem_span_pair.mp (h a (Finset.mem_insert_self a T))
    obtain ⟨z, w, hzw⟩ := Ideal.mem_span_pair.mp
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Ideal.mem_span_pair]
    exact ⟨x * z, x * c a * w + y * z * ∏ i ∈ T, c i + y * w * g, by rw [← hxy, ← hzw]; ring⟩

/-- A polynomial `u` lying in the ideals `(c, g)` of `ℤ[q]` for integers `c` of unbounded
absolute value, with `g` monic, is divisible by `g`: the remainder of `u` modulo `g` has
coefficients divisible by all these `c`. -/
theorem dvd_of_forall_exists_mem_span_pair {g u : ℤ[X]} (hg : g.Monic)
    (h : ∀ B : ℕ, ∃ c : ℤ, (B : ℤ) < |c| ∧ u ∈ Ideal.span {C c, g}) : g ∣ u := by
  rw [← modByMonic_eq_zero_iff_dvd hg]
  ext k
  rw [coeff_zero]
  obtain ⟨c, hc, hu⟩ := h ((u %ₘ g).coeff k).natAbs
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.mp hu
  have h1 : (u %ₘ g).coeff k = c * (a %ₘ g).coeff k := by
    rw [← hab, add_modByMonic, mul_self_modByMonic hg, add_zero, mul_comm a, ← smul_eq_C_mul,
      smul_modByMonic, coeff_smul, smul_eq_mul]
  refine Int.eq_zero_of_abs_lt_dvd (m := |c|) ((abs_dvd c _).mpr ⟨_, h1⟩) ?_
  rwa [Int.abs_eq_natAbs]

end CatLib
