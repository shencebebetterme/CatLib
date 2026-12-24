/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 19:05:43 +08:00
-/
module

public import CatLib.FusionRing.Analysis.FusionNorm

/-! # Bounds on real fusion coefficients

Liu, Palcoux and Wu, Proposition 8.1 and Etingof, Nikshych and
Ostrik, Proposition 2.1. The same estimates hold for nonintegral
nonnegative structure constants. The last bound covers all six
pairs of positions, including when labels coincide.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionAlgebraBasis
open scoped Classical
open Finset
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {I A : Type*} [Fintype I] [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
  (B : FusionAlgebraBasis I A)
local notation "d" => B.dimension
local notation "N" => B.coeff

theorem dimension_pos (i : I) : 0 < d i := zero_lt_one.trans_le (B.dimension_ge_one i)

theorem coeff_le_ratio (i j k : I) : N i j k ≤ d i * d j / d k := by
  rw [le_div_iff₀ (B.dimension_pos k),B.dimension_mul]
  exact single_le_sum (fun l _ => mul_nonneg (B.coeff_nonneg i j l) (B.dimension_pos l).le)
    (mem_univ k)

theorem coeff_le_left_ratio (i j k : I) : N i j k ≤ d k * (d i / d j) := by
  rw [B.coeff_frobenius,← mul_div_assoc,mul_comm (d k),← B.dimension_dual i]
  exact B.coeff_le_ratio _ _ _

theorem coeff_le_right_ratio (i j k : I) : N i j k ≤ d k * (d j / d i) := by
  rw [B.coeff_frobenius_right,← mul_div_assoc,← B.dimension_dual j]
  exact B.coeff_le_ratio _ _ _

theorem coeff_interpolate (i j k : I) {a : ℝ} (lo : -1 ≤ a) (hi : a ≤ 1) :
    N i j k ≤ d k * (d i / d j) ^ a := by
  rcases le_total 1 (d i / d j) with h | h
  · apply (B.coeff_le_right_ratio i j k).trans
    apply mul_le_mul_of_nonneg_left _ (B.dimension_pos k).le
    simpa only [Real.rpow_neg_one,inv_div] using Real.rpow_le_rpow_of_exponent_le h lo
  · apply (B.coeff_le_left_ratio i j k).trans
    apply mul_le_mul_of_nonneg_left _ (B.dimension_pos k).le
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
      (div_pos (B.dimension_pos i) (B.dimension_pos j)) h hi

theorem coeff_rpow (i j k : I) {t : ℝ} (ht : 1 ≤ t) :
    N i j k ≤ d k * (d i / d j) ^ ((2-t)/t) :=
  B.coeff_interpolate i j k ((le_div_iff₀ (by linarith : 0 < t)).mpr (by linarith))
    ((div_le_iff₀ (by linarith : 0 < t)).mpr (by linarith))

theorem coeff_le_dimension (i j k : I) : N i j k ≤ d k := by
  simpa using B.coeff_interpolate i j k (a := 0) (by norm_num) (by norm_num)

theorem coeff_le_min (i j k : I) : N i j k ≤ min (d i) (min (d j) (d k)) := by
  refine le_min ?_ (le_min ?_ (B.coeff_le_dimension i j k))
  · rw [B.coeff_frobenius_right]
    exact B.coeff_le_dimension _ _ _
  · rw [B.coeff_frobenius]
    exact B.coeff_le_dimension _ _ _

theorem coeff_square_sum (i j : I) : ∑ k, N i j k ^ 2 ≤ min (d i ^ 2) (d j ^ 2) := by
  have bound (x y : I) (e : d i * d j = d x * d y)
      (h : ∀ k, N i j k ≤ d k * (d x / d y)) : ∑ k, N i j k ^ 2 ≤ d x ^ 2 := by
    calc
      _ ≤ ∑ k, N i j k * (d k * (d x / d y)) := sum_le_sum fun k _ => by
        rw [pow_two]; exact mul_le_mul_of_nonneg_left (h k) (B.coeff_nonneg _ _ _)
      _ = d x^2 := by
        simp_rw [← mul_assoc]
        rw [← Finset.sum_mul,← B.dimension_mul,e]
        have := B.dimension_pos y
        field_simp
  exact le_min (bound i j rfl (B.coeff_le_left_ratio i j))
    (bound j i (mul_comm _ _) (B.coeff_le_right_ratio i j))

theorem coeff_overlap (i j k l : I) :
    ∑ s, N i j s * N k l s ≤ min (min (d i * d j) (d k * d l))
      (min (min (d i * d k) (d i * d l)) (min (d j * d k) (d j * d l))) := by
  have h (a b c e : I) : ∑ s, N a b s * N c e s ≤ d a * d b := by
    rw [B.dimension_mul]
    exact sum_le_sum fun s _ =>
      mul_le_mul_of_nonneg_left (B.coeff_le_dimension _ _ _) (B.coeff_nonneg _ _ _)
  refine le_min (le_min (h i j k l) (by simpa only [mul_comm (N k l _)] using h k l i j)) ?_
  have sq (a b : I) : √(∑ s, N a b s ^ 2) ≤ min (d a) (d b) := by
    obtain ⟨p,q⟩ := le_min_iff.mp (B.coeff_square_sum a b)
    exact le_min (Real.sqrt_le_iff.mpr ⟨(B.dimension_pos a).le,p⟩)
      (Real.sqrt_le_iff.mpr ⟨(B.dimension_pos b).le,q⟩)
  rw [← mul_min_of_nonneg _ _ (B.dimension_pos i).le,← mul_min_of_nonneg _ _ (B.dimension_pos j).le,
    ← min_mul_of_nonneg _ _ (le_min (B.dimension_pos k).le (B.dimension_pos l).le)]
  exact (Real.sum_mul_le_sqrt_mul_sqrt univ (N i j) (N k l)).trans
    (mul_le_mul (sq i j) (sq k l) (Real.sqrt_nonneg _) (le_min
      (B.dimension_pos i).le (B.dimension_pos j).le))

end CatLib.FusionAlgebraBasis
