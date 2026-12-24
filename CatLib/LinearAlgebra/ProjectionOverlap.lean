/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 22:01:14 +08:00
-/
module

public import CatLib.LinearAlgebra.JointSpectrum
public import CatLib.LinearAlgebra.TraceOrthogonal

/-! # Comparing two spectral resolutions

Orthogonal families need not commute. The trace of the product of two
projections is a nonnegative weight supported exactly on the nonzero
products. Diagonal operators agree precisely when their values agree
on this support.
-/

@[expose] public section
noncomputable section
namespace CatLib.ProjectionFamily
open Finset
open scoped Classical ComplexOrder
set_option backward.isDefEq.respectTransparency false
variable {I J A : Type*} [Fintype I] [Fintype J] [Ring A] [StarRing A]
  [Algebra ℂ A] (P : ProjectionFamily I A) (Q : ProjectionFamily J A)

def diag (f : I → ℝ) : A := ∑ i, (f i : ℂ) • P.proj i

theorem diag_one : P.diag (fun _ => 1) = 1 := by simp [diag,P.complete]

theorem diag_left (f : I → ℝ) (i : I) : P.diag f * P.proj i = (f i : ℂ) • P.proj i := by
  rw [diag,sum_mul,Fintype.sum_eq_single i,smul_mul_assoc,(P.projection i).isIdempotentElem.eq]
  exact fun j h => by rw [smul_mul_assoc,P.orthogonal h,smul_zero]

theorem diag_right (f : I → ℝ) (i : I) : P.proj i * P.diag f = (f i : ℂ) • P.proj i := by
  rw [diag,mul_sum,Fintype.sum_eq_single i,mul_smul_comm,(P.projection i).isIdempotentElem.eq]
  exact fun j h => by rw [mul_smul_comm,P.orthogonal h.symm,smul_zero]

theorem diag_mul (f g : I → ℝ) :
    P.diag f * P.diag g = P.diag (fun i => f i * g i) := by
  conv_lhs => rhs; rw [diag]
  rw [mul_sum]
  conv_rhs => rw [diag]
  exact sum_congr rfl fun i _ => by
    rw [mul_smul_comm,P.diag_left,smul_smul,mul_comm,Complex.ofReal_mul]

theorem diag_cross (f : I → ℝ) (g : J → ℝ) :
    P.diag f * Q.diag g = ∑ i, ∑ j, (↑(f i * g j) : ℂ) • (P.proj i * Q.proj j) := by
  rw [diag,diag,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by
    rw [smul_mul_assoc,mul_smul_comm,smul_smul,Complex.ofReal_mul]

theorem diag_eq_iff (f : I → ℝ) (g : J → ℝ) :
    P.diag f = Q.diag g ↔ ∀ i j, P.proj i * Q.proj j ≠ 0 → f i = g j := by
  constructor
  · intro e i j ne
    apply Complex.ofReal_injective
    apply smul_left_injective ℂ ne
    dsimp only
    rw [← smul_mul_assoc,← P.diag_right,e,mul_assoc,Q.diag_left,mul_smul_comm]
  intro h
  conv_lhs => rw [← mul_one (P.diag f),← Q.diag_one,P.diag_cross]
  conv_rhs => rw [← one_mul (Q.diag g),← P.diag_one,P.diag_cross]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases z : P.proj i * Q.proj j = 0
  · simp [z]
  rw [h i j z,mul_one,one_mul]

theorem trace_diag (t : A →ₗ[ℂ] ℂ) (f : I → ℝ) :
    (t (P.diag f)).re = ∑ i, (t (P.proj i)).re * f i := by
  simp only [diag,map_sum,map_smul,smul_eq_mul,Complex.re_sum,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem trace_cross (t : A →ₗ[ℂ] ℂ) (f : I → ℝ) (g : J → ℝ) :
    (t (P.diag f * Q.diag g)).re =
      ∑ i, ∑ j, (t (P.proj i * Q.proj j)).re * (f i * g j) := by
  rw [P.diag_cross]
  simp only [map_sum,map_smul,smul_eq_mul,Complex.re_sum,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

variable [StarModule ℂ A] {t : A →ₗ[ℂ] ℂ}

theorem star_diag (f : I → ℝ) : star (P.diag f) = P.diag f := by
  rw [diag,star_sum]
  exact sum_congr rfl fun i _ => by
    rw [star_smul,Complex.star_def,Complex.conj_ofReal,
      show star (P.proj i) = _ from (P.projection i).isSelfAdjoint]

theorem diag_positive {f : I → ℝ} (h : ∀ i, 0 ≤ f i) : IsStarSquare (P.diag f) := by
  refine ⟨P.diag (fun i => √(f i)),?_⟩
  rw [P.star_diag,P.diag_mul]
  simp only [Real.mul_self_sqrt (h _)]

theorem overlap_nonneg (ht : IsPositiveTrace t) (i : I) (j : J) :
    0 ≤ (t (P.proj i * Q.proj j)).re :=
  (Complex.nonneg_iff.mp (ht.positive_pair (.projection (P.projection i))
    (.projection (Q.projection j)))).1

theorem overlap_pos (ht : IsPositiveTrace t) {i : I} {j : J}
    (n : P.proj i * Q.proj j ≠ 0) : 0 < (t (P.proj i * Q.proj j)).re := by
  apply (P.overlap_nonneg Q ht i j).lt_of_ne
  intro e
  apply n
  apply (ht.orthogonal_iff (.projection (P.projection i)) (.projection (Q.projection j))).mp
  exact Complex.ext e.symm (Complex.nonneg_iff.mp
    (ht.positive_pair (.projection (P.projection i)) (.projection (Q.projection j)))).2.symm

end CatLib.ProjectionFamily
