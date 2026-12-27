/-
Copyright 2026 Anthropic PBC. Apache-2.0.
Adapted for CatLib from quantum-topology 4934c65, Lean 4.35.
-/
module

public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp

/-! # Degree and spectral values of the Chebyshev polynomials C and S
-/

@[expose] public section
noncomputable section
namespace Polynomial.Chebyshev
open Polynomial

theorem monic_S_and_natDegree (R : Type*) [CommRing R] [Nontrivial R] : ∀ n : ℕ,
    (Chebyshev.S R n).Monic ∧ (Chebyshev.S R n).natDegree = n
  | 0 => by simp
  | 1 => by simp [monic_X]
  | n + 2 => by
    obtain ⟨hm, hd⟩ := monic_S_and_natDegree R (n + 1)
    obtain ⟨hm', hd'⟩ := monic_S_and_natDegree R n
    push_cast at hm hd
    have hX : ((Polynomial.X : R[X]) * Chebyshev.S R ((n : ℤ) + 1)).Monic := monic_X.mul hm
    have hdX : ((Polynomial.X : R[X]) * Chebyshev.S R ((n : ℤ) + 1)).natDegree = n + 2 := by
      rw [monic_X.natDegree_mul hm, natDegree_X, hd]; omega
    have hlt : (Chebyshev.S R (n : ℤ)).degree <
        ((Polynomial.X : R[X]) * Chebyshev.S R ((n : ℤ) + 1)).degree := by
      rw [degree_eq_natDegree hX.ne_zero, degree_eq_natDegree hm'.ne_zero, hdX, hd']
      exact_mod_cast (by omega : n < n + 2)
    push_cast
    rw [Chebyshev.S_add_two]
    exact ⟨hX.sub_of_left hlt,
      by rw [← hdX]; exact natDegree_eq_of_degree_eq (degree_sub_eq_left_of_degree_lt hlt)⟩

lemma S_comp_neg_X (R : Type*) [CommRing R] (n : ℕ) :
    (Chebyshev.S R n).comp (-X) = (-1 : R[X]) ^ n * Chebyshev.S R n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih₁ ih₂ =>
    rw [show ((n + 1 + 1 : ℕ) : ℤ) = (n : ℤ) + 2 by push_cast; ring, Chebyshev.S_add_two, sub_comp,
      mul_comp, X_comp, ih₁, show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; rfl, ih₂]
    ring

variable {K : Type*} [Field K]

/-- The Chebyshev polynomial `S n` at `-(u + u⁻¹)`, with its denominator cleared. -/
theorem S_eval_neg_add_inv_mul {u : K} (hu : u ≠ 0) (n : ℕ) :
    (Chebyshev.S K (n : ℤ)).eval (-(u + u⁻¹)) * (u - u⁻¹) =
      (-1) ^ n * (u ^ (n + 1) - u⁻¹ ^ (n + 1)) := by
  have h : u * u⁻¹ = 1 := mul_inv_cancel₀ hu
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp; ring
  | more n ih0 ih1 =>
    rw [show ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 by push_cast; rfl, Chebyshev.S_add_two, eval_sub,
      eval_mul, eval_X, show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; rfl, sub_mul,
      mul_assoc, ih1, ih0]
    linear_combination (-(-1 : K) ^ n * u⁻¹ ^ (n + 1) + (-1) ^ n * u ^ (n + 1)) * h

lemma C_eval_add_inv {x : K} (hx : x ≠ 0) (k : ℕ) :
    (Chebyshev.C K (k : ℤ)).eval (x + x⁻¹) = x ^ k + (x ^ k)⁻¹ := by
  induction k using Nat.twoStepInduction with
  | zero => simp [Chebyshev.C_zero]; norm_num
  | one => simp
  | more k h0 h1 =>
    push_cast at *
    rw [Chebyshev.C_add_two, eval_sub, eval_mul, eval_X, h0, h1]
    field_simp
    ring

end Polynomial.Chebyshev
