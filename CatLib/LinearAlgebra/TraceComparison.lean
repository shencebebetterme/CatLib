/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 22:03:08 +08:00
-/
module

public import CatLib.LinearAlgebra.ProjectionOverlap
public import Mathlib.Analysis.MeanInequalities

/-! # Equality in weighted trace inequalities

Trace pairings of diagonal operators on two independently chosen
resolutions are expectations against the same weights. Thus equality
in a pointwise bound can be tested on all nonzero products.
-/

@[expose] public section
noncomputable section
namespace CatLib.ProjectionFamily
open Finset
open scoped Classical ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {I J A : Type*} [Fintype I] [Fintype J] [Ring A] [StarRing A]
  [Algebra ℂ A] [StarModule ℂ A] (P : ProjectionFamily I A) (Q : ProjectionFamily J A)
  {t : A →ₗ[ℂ] ℂ} (ht : IsPositiveTrace t)
include ht

theorem compare_iff {f g : I → J → ℝ} (h : ∀ i j, f i j ≤ g i j) :
    (∑ i, ∑ j, (t (P.proj i * Q.proj j)).re * f i j) =
      (∑ i, ∑ j, (t (P.proj i * Q.proj j)).re * g i j) ↔
    ∀ i j, P.proj i * Q.proj j ≠ 0 → f i j = g i j := by
  have l (i : I) (j : J) (_ : j ∈ univ) :=
    mul_le_mul_of_nonneg_left (h i j) (P.overlap_nonneg Q ht i j)
  constructor
  · intro e i j n
    have a := (sum_eq_sum_iff_of_le fun k _ => sum_le_sum (l k)).mp e i (mem_univ _)
    exact mul_left_cancel₀ (P.overlap_pos Q ht n).ne'
      ((sum_eq_sum_iff_of_le (l i)).mp a j (mem_univ _))
  intro e
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases n : P.proj i * Q.proj j = 0
  · simp [n]
  rw [e i j n]

omit ht [StarModule ℂ A] in
theorem weighted_marginals (t : A →ₗ[ℂ] ℂ) (a b : ℝ) (d : I → ℝ) (e : J → ℝ) :
    (∑ i, ∑ j, (t (P.proj i * Q.proj j)).re * (a*d i + b*e j)) =
      a * (t (P.diag d)).re + b * (t (Q.diag e)).re := by
  conv_rhs =>
    lhs; rhs; arg 1; arg 2
    rw [← mul_one (P.diag d),← Q.diag_one]
  conv_rhs =>
    rhs; rhs; arg 1; arg 2
    rw [← one_mul (Q.diag e),← P.diag_one]
  rw [P.trace_cross,P.trace_cross]
  simp only [mul_sum,← sum_add_distrib,one_mul,mul_one]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem trace_amgm_iff {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a+b = 1)
    {d : I → ℝ} {e : J → ℝ} (hd : ∀ i, 0 ≤ d i) (he : ∀ j, 0 ≤ e j) :
    (t (P.diag (fun i => d i ^ a) * Q.diag (fun j => e j ^ b))).re =
      a * (t (P.diag d)).re + b * (t (Q.diag e)).re ↔ P.diag d = Q.diag e := by
  rw [P.trace_cross,← P.weighted_marginals,
    P.compare_iff Q ht (fun i j => Real.geom_mean_le_arith_mean2_weighted ha.le hb.le
      (hd i) (he j) h),P.diag_eq_iff]
  simp_rw [Real.geom_mean_eq_arith_mean2_weighted_iff_of_pos ha hb (hd _) (he _) h]

theorem trace_cap_iff {c : ℝ} {d : I → ℝ} {e : J → ℝ} (hd : ∀ i, d i ≤ c)
    (he : ∀ j, 0 ≤ e j) :
    (t (P.diag d * Q.diag e)).re = c * (t (Q.diag e)).re ↔
      ∀ i j, P.proj i * Q.proj j ≠ 0 → e j ≠ 0 → d i = c := by
  have m := P.weighted_marginals Q t 0 c d e
  simp only [zero_mul,zero_add] at m
  rw [P.trace_cross,← m,
    P.compare_iff Q ht (fun i j => mul_le_mul_of_nonneg_right (hd i) (he j))]
  exact ⟨fun h i j n p => mul_right_cancel₀ p (h i j n),fun h i j n => by
    by_cases p : e j = 0
    · rw [p,mul_zero,mul_zero]
    rw [h i j n p]⟩

end CatLib.ProjectionFamily
