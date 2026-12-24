/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 22:04:53 +08:00
-/
module

public import CatLib.LinearAlgebra.TraceComparison
public import CatLib.LinearAlgebra.Modulus

/-! # Spectral projections and the norm endpoint of Hölder

The projection of the right modulus at its largest spectral value
acts as the identity on the range of the second input exactly when
the trace pairing of the two moduli saturates the norm bound.
-/

@[expose] public section
noncomputable section
namespace CatLib
open Finset
open scoped Classical ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

variable {I J A : Type*} [Fintype I] [Fintype J] [Ring A] [StarRing A] [Algebra ℂ A]
namespace ProjectionFamily
variable (P : ProjectionFamily I A) (Q : ProjectionFamily J A)

def level (d : I → ℝ) (c : ℝ) := P.diag (fun i => if d i = c then 1 else 0)

theorem level_projection [StarModule ℂ A] (d : I → ℝ) (c : ℝ) :
    IsStarProjection (P.level d c) := by
  refine ⟨?_,P.star_diag _⟩
  unfold IsIdempotentElem level
  rw [P.diag_mul]
  congr 1
  ext i
  split <;> simp

theorem level_fixed (d : I → ℝ) (c : ℝ) (z : A) :
    P.level d c * z = z ↔ ∀ i, P.proj i * z ≠ 0 → d i = c := by
  constructor
  · intro h i n
    by_contra e
    apply n
    rw [← h,← mul_assoc,level,P.diag_right,ite_eq_right e,Complex.ofReal_zero,zero_smul,zero_mul]
  intro h
  conv_rhs => rw [← one_mul z,← P.complete,sum_mul]
  rw [level,diag,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc]
  by_cases n : P.proj i * z = 0
  · rw [n,smul_zero]
  rw [ite_eq_left (h i n),Complex.ofReal_one,one_smul]

theorem level_eigen (d : I → ℝ) (c : ℝ) (z : A) :
    P.level d c * z = z ↔ P.diag d * z = (c : ℂ) • z := by
  rw [P.level_fixed]
  constructor
  · intro h
    conv_rhs => rw [← one_mul z,← P.complete,sum_mul,smul_sum]
    rw [diag,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc]
    by_cases n : P.proj i * z = 0
    · rw [n,smul_zero,smul_zero]
    rw [h i n]
  intro h i n
  apply Complex.ofReal_injective
  apply smul_left_injective ℂ n
  dsimp only
  rw [← smul_mul_assoc,← P.diag_right,mul_assoc,h,mul_smul_comm]

theorem level_diag (d : I → ℝ) (e : J → ℝ) (c : ℝ) :
    P.level d c * Q.diag e = Q.diag e ↔
      ∀ i j, P.proj i * Q.proj j ≠ 0 → e j ≠ 0 → d i = c := by
  rw [P.level_fixed]
  constructor
  · intro h i j n p
    apply h
    intro m
    have r := congrArg (· * Q.proj j) m
    rw [mul_assoc,Q.diag_left,mul_smul_comm,zero_mul] at r
    exact (smul_ne_zero (Complex.ofReal_ne_zero.mpr p) n) r
  intro h i n
  by_contra ne
  apply n
  rw [diag,mul_sum]
  refine sum_eq_zero fun j _ => ?_
  rw [mul_smul_comm]
  by_cases r : P.proj i * Q.proj j = 0
  · rw [r,smul_zero]
  rw [show e j = 0 by by_contra k; exact ne (h i j r k),Complex.ofReal_zero,zero_smul]

end ProjectionFamily

namespace IsPositiveTrace
variable [StarModule ℂ A] {t : A →ₗ[ℂ] ℂ} (ht : IsPositiveTrace t) [FiniteDimensional ℂ A]

def topProjection (x : A) : A :=
  (ht.expansion x).frame.resolution.level (ht.singularValue x) (ht.schatten 0 x)

theorem top_projection (x : A) : IsStarProjection (ht.topProjection x) :=
  (ht.expansion x).frame.resolution.level_projection _ _

theorem top_eigen (x z : A) :
    ht.topProjection x * z = z ↔ ht.modulus x * z = (ht.schatten 0 x : ℂ) • z :=
  (ht.expansion x).frame.resolution.level_eigen (ht.singularValue x) _ _

theorem modulus_range (x : A) : ht.rangeProj (ht.modulus x) = ht.rangeProj (star x) := by
  symm
  apply ht.range_unique (ht.range_projection _)
  intro u
  rw [← ht.range_mul_iff]
  constructor
  · intro h
    conv => lhs; rhs; rw [← (ht.modulus_positive _).star_eq,← ht.polar_adjoint,star_mul,star_star]
    rw [← mul_assoc,h,← star_star (ht.polar x),← star_mul,ht.polar_adjoint,
      (ht.modulus_positive _).star_eq]
  intro h
  conv_lhs => rhs; rw [← ht.polar_mul x,star_mul,(ht.modulus_positive _).star_eq]
  rw [← mul_assoc,h,← (ht.modulus_positive _).star_eq,← star_mul,ht.polar_mul]

theorem trace_top_iff (x y : A) :
    (t (ht.modulus x * ht.modulus (star y))).re = ht.schatten 0 x * ht.schatten 1 y ↔
      ht.topProjection x * ht.rangeProj y = ht.rangeProj y := by
  have h := ((ht.expansion x).frame.resolution.trace_cap_iff
    (ht.expansion (star y)).frame.resolution ht (fun i => (ht.singularValue_mem x i).2)
      (fun j => (ht.singularValue_mem (star y) j).1)).trans
        (ProjectionFamily.level_diag _ _ _ _ _).symm
  change (t (ht.modulus x * ht.modulus (star y))).re =
    ht.schatten 0 x * (t (ht.modulus (star y))).re ↔
      ht.topProjection x * ht.modulus (star y) = ht.modulus (star y) at h
  rwa [ht.modulus_trace,ht.schatten_star (by simp),ht.range_mul_iff,ht.modulus_range,star_star] at h

end IsPositiveTrace
end CatLib
