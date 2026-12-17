/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-13 19:39:01 +08:00
-/
module

public import Mathlib.RingTheory.PowerSeries.Basic

/-! # The finite-type degree bound for formal crossing resolutions -/

@[expose] public section
noncomputable section
namespace CatLib.Vassiliev
open PowerSeries
variable {R : Type*} [Ring R]
/-- Each unresolved crossing gives the positive resolution minus the negative one.
The surrounding braid factors have already been composed with the two alternatives. -/
noncomputable def resolve (tail : PowerSeries R) : List (PowerSeries R × PowerSeries R) → PowerSeries R
  | [] => tail
  | (p,m) :: xs => p * resolve tail xs - m * resolve tail xs
/-- When each pair agrees at the classical specialization, a diagram with n
double points contributes only from degree n onwards, for noncommuting crossing operators. -/
theorem resolution_divisible (tail : PowerSeries R) (xs : List (PowerSeries R × PowerSeries R))
    (same : ∀ a ∈ xs, constantCoeff a.1 = constantCoeff a.2) :
    ∃ f, resolve tail xs = X ^ xs.length * f := by
  induction xs with
  | nil => exact ⟨tail, by simp [resolve]⟩
  | cons a xs ih =>
    obtain ⟨f,hf⟩ := ih (fun b hb ↦ same b (List.mem_cons_of_mem _ hb))
    have zero : constantCoeff (a.1 - a.2) = 0 := by rw [map_sub, same a (List.mem_cons_self ..), sub_self]
    have factor := eq_X_mul_shift_add_const (a.1 - a.2)
    simp only [zero, map_zero, add_zero] at factor
    refine ⟨(PowerSeries.mk fun n ↦ coeff (n+1) (a.1-a.2)) * f, ?_⟩
    rw [resolve, ← sub_mul, factor, hf, List.length_cons, pow_succ']
    simp only [mul_assoc]
    congr 1
    rw [← mul_assoc, ← mul_assoc, (commute_X _).symm.pow_left xs.length |>.eq]
    simp
/-- The order-r coefficient annihilates every alternating resolution with more than r double points. -/
theorem coefficient_resolution_eq_zero (tail : PowerSeries R) (xs : List (PowerSeries R × PowerSeries R))
    (same : ∀ a ∈ xs, constantCoeff a.1 = constantCoeff a.2) (r : ℕ) (hr : r < xs.length) :
    coeff r (resolve tail xs) = 0 := by
  obtain ⟨f,hf⟩ := resolution_divisible tail xs same
  rw [hf, coeff_X_pow_mul']
  simp [hr.not_ge]
end CatLib.Vassiliev
