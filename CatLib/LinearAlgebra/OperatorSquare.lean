/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 21:11:27 +08:00
-/
module

public import CatLib.LinearAlgebra.TraceRange

/-! # Positivity and operator norm for a finite faithful trace

The algebraic positive cone detects the operator norm. A self-adjoint
contraction has positive complement.
-/

@[expose] public section
noncomputable section
namespace CatLib.IsPositiveTrace
open scoped Classical ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
attribute [local irreducible] schatten
variable {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    [FiniteDimensional ℂ A] {t : A →ₗ[ℂ] ℂ} (ht : IsPositiveTrace t)
include ht

theorem square_iff {x : A} (h : star x = x) :
    IsStarSquare x ↔ ∀ y, 0 ≤ t (star y * x * y) := by
  refine ⟨?_,fun a => ht.square_of_tests x h ?_⟩
  · rintro ⟨z,rfl⟩ y
    rw [← mul_assoc,← star_mul,mul_assoc]
    exact ht.square_nonneg _
  intro y
  rw [← mul_assoc,ht.1,← mul_assoc]
  exact a y

theorem square_iff_re {x : A} (h : star x = x) :
    IsStarSquare x ↔ ∀ y, 0 ≤ (t (star y * x * y)).re := by
  rw [ht.square_iff h]
  refine forall_congr' fun y => ?_
  have e := ht.2.1 (star y * x * y)
  rw [star_mul,star_mul,h,star_star,← mul_assoc,Complex.star_def] at e
  have m := congrArg Complex.im e
  rw [Complex.conj_im] at m
  rw [Complex.nonneg_iff,and_iff_left (by linarith : 0 = (t (star y*x*y)).im)]

theorem op_iff_square {x : A} {c : ℝ} (p : 0 ≤ c) :
    ht.schatten 0 x ≤ c ↔ IsStarSquare (((c^2 : ℝ) : ℂ) • (1 : A) - star x*x) := by
  rw [ht.op_le_iff_left p,ht.square_iff_re (by
    rw [star_sub,star_smul,Complex.star_def,Complex.conj_ofReal,star_one,star_mul,star_star])]
  refine forall_congr' fun y => ?_
  rw [← sq_le_sq₀ (ht.schatten_nonneg _ _) (mul_nonneg p (ht.schatten_nonneg _ _)),mul_pow,
    ht.schatten_two,ht.schatten_two,mul_sub,mul_smul_comm,mul_one,sub_mul,smul_mul_assoc,
    map_sub,map_smul,smul_eq_mul,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,sub_nonneg,star_mul]
  simp only [mul_assoc]

theorem square_complement {x : A} (sa : star x = x) (hx : ht.schatten 0 x ≤ 1) :
    IsStarSquare (1-x) := by
  apply (ht.square_iff_re (by rw [star_sub,star_one,sa])).mpr
  intro y
  have a := ht.re_pair_le y (x*y)
  have k := pow_le_pow_left₀ (ht.schatten_nonneg _ _) ((ht.op_le_iff_left zero_le_one).mp hx y) 2
  rw [one_mul,ht.schatten_two,ht.schatten_two] at k
  rw [mul_sub,mul_one,sub_mul,mul_assoc (star y) x,map_sub,Complex.sub_re]
  linarith

end CatLib.IsPositiveTrace
