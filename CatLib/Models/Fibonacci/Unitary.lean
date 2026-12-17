/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-08 08:28:23 +08:00
-/
module

public import CatLib.Models.Fibonacci
public import CatLib.Models.GradedHilbert.Recoupling

/-! # Unitary Fibonacci coefficients and Hilbert realization -/

@[expose] public section
noncomputable section
namespace CatLib.Fibonacci
open Label

/-- The Fibonacci associator is real in the orthogonal channel basis. -/
theorem associator_real (a b c d e f : Label) :
    star (recoupling.F a b c d e f) = recoupling.F a b c d e f := by
  change star (F a b c d e f) = F a b c d e f
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;>
    simp [F, allowed, u, s]

/-- The Hilbert realization of the Fibonacci associator. -/
def unitaryModel : GradedHilbert.UnitaryModel Category :=
  GradedHilbert.ofRealRecoupling recoupling associator_real

/-- Complex conjugation reverses the Fibonacci exchange phase. -/
theorem star_q : star q = q⁻¹ := by
  have sum : star q + q = -u := by
    simp [q, u]
    ring
  apply eq_inv_of_mul_eq_one_left
  linear_combination q * sum - q_sq

theorem braiding_phase (a b c : Label) (h : channels.allows a b c) :
    star (R a b c) = (R a b c)⁻¹ := by
  change allowed a b c = true at h
  cases a <;> cases b <;> cases c <;> simp [R, braiding, h, star_q, inv_pow]

theorem twist_phase (a : Label) : star (twist a : ℂ) = (twist a : ℂ)⁻¹ := by
  cases a <;> simp [twist, star_q, inv_pow]

theorem dimension_positive (a : Label) : ∃ d : ℝ, 0 < d ∧ dimension a = (d : ℂ) := by
  cases a with
  | vacuum => exact ⟨1, zero_lt_one, by simp [dimension]⟩
  | tau =>
    refine ⟨1 + (Real.sqrt 5 - 1) / 2, ?_, by simp [dimension, u]⟩
    linarith [Real.sqrt_nonneg 5]

end CatLib.Fibonacci
