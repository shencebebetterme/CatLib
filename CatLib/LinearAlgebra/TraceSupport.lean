/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 20:25:21 +08:00
-/
module

public import CatLib.LinearAlgebra.Schatten

/-! # Range projections in a finite tracial star algebra

The range projection generates the same right ideal as the original
element. It is characterized by its left identities. Source and range
have the same trace.
-/

@[expose] public section
noncomputable section
namespace CatLib
open Finset
open scoped Classical ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {I A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]

namespace PartialFrame
variable [Fintype I] (F : PartialFrame I A)

omit [Algebra ℂ A] [StarModule ℂ A] in
theorem final_vec (i : I) : F.finalProj * F.vec i = F.vec i := by
  rw [finalProj,sum_mul,Fintype.sum_eq_single i,F.target_vec]
  exact fun j h => by rw [target,mul_assoc,F.left h,mul_zero]

omit [StarModule ℂ A] in
theorem final_combine (f : I → ℂ) : F.finalProj * F.combine f = F.combine f := by
  simp only [F.combine_eq,mul_sum,mul_smul_comm,F.final_vec]

omit [StarModule ℂ A] in
theorem final_mul_iff {f : I → ℂ} (nf : ∀ i, f i ≠ 0) (u : A) :
    u * F.combine f = F.combine f ↔ u * F.finalProj = F.finalProj := by
  constructor
  · intro h
    rw [finalProj,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    have m := congrArg (fun z => z * F.source i) h
    rw [mul_assoc,F.combine_source,mul_smul_comm] at m
    rw [target,← mul_assoc,show u * F.vec i = _ from smul_right_injective _ (nf i) m]
  intro h
  calc
    _ = u * (F.finalProj * F.combine f) := by rw [F.final_combine]
    _ = _ := by rw [← mul_assoc,h,F.final_combine]

theorem trace_final {t : A →ₗ[ℂ] ℂ} (ht : IsPositiveTrace t) :
    t F.finalProj = ∑ i, (F.mass t i : ℂ) := by
  rw [finalProj,map_sum]
  exact sum_congr rfl fun i _ => by rw [F.mass_cast ht,target,source,ht.1]

end PartialFrame

namespace IsPositiveTrace
variable [FiniteDimensional ℂ A] {t : A →ₗ[ℂ] ℂ} (ht : IsPositiveTrace t)

def rangeProj (x : A) := (ht.expansion x).frame.finalProj

def size (x : A) := (t (ht.rangeProj x)).re

theorem range_projection (x : A) : IsStarProjection (ht.rangeProj x) :=
  (ht.expansion x).frame.final_projection

theorem range_mul (x : A) : ht.rangeProj x * x = x := by
  let D := ht.expansion x
  exact (congrArg (ht.rangeProj x * ·) D.combine.symm).trans
    ((D.frame.final_combine _).trans D.combine)

theorem range_mul_iff (x u : A) : u*x=x ↔ u*ht.rangeProj x = ht.rangeProj x := by
  let D := ht.expansion x
  conv_lhs => rw [← D.combine]
  exact D.frame.final_mul_iff D.coeff_ne _

theorem range_unique {p x : A} (hp : IsStarProjection p)
    (e : ∀ u, u*x = x ↔ u*p = p) : ht.rangeProj x = p := by
  have l := (e _).mp (ht.range_mul x)
  have r := (ht.range_mul_iff x p).mp ((e _).mpr hp.isIdempotentElem)
  have h := congrArg star l
  rw [star_mul,show star p = _ from hp.isSelfAdjoint,
    show star (ht.rangeProj x) = _ from (ht.range_projection _).isSelfAdjoint,r] at h
  exact h

theorem range_combine [Fintype I] (F : PartialFrame I A) {f : I → ℂ} (nf : ∀ i, f i ≠ 0) :
    ht.rangeProj (F.combine f) = F.finalProj :=
  ht.range_unique F.final_projection (F.final_mul_iff nf)

theorem range_smul {r : ℂ} (n : r ≠ 0) (x : A) : ht.rangeProj (r • x) = ht.rangeProj x := by
  apply ht.range_unique (ht.range_projection x)
  intro u
  rw [mul_smul_comm,← ht.range_mul_iff]
  exact (smul_right_injective _ n).eq_iff

theorem range_eq {p : A} (hp : IsStarProjection p) : ht.rangeProj p = p :=
  ht.range_unique hp fun _ => Iff.rfl

theorem range_zero : ht.rangeProj 0 = 0 := ht.range_eq ⟨mul_zero _,star_zero _⟩

theorem range_star (x : A) : ht.rangeProj (star x) = (ht.expansion x).frame.initial := by
  let D := ht.expansion x
  conv_lhs => rw [← D.combine,D.frame.star_combine,ht.range_combine D.frame.adjoint (f := star D.coeff)
    (fun i => star_ne_zero.mpr (D.coeff_ne i)),D.frame.adjoint_final]

theorem size_eq (x : A) : ht.size x = ∑ i, (ht.expansion x).frame.mass t i := by
  rw [size,rangeProj,PartialFrame.trace_final _ ht,Complex.re_sum]
  simp only [Complex.ofReal_re]

theorem size_cast (x : A) : (ht.size x : ℂ) = t (ht.rangeProj x) := by
  rw [ht.size_eq,rangeProj,PartialFrame.trace_final _ ht,Complex.ofReal_sum]

theorem size_nonneg (x : A) : 0 ≤ ht.size x := by
  rw [ht.size_eq]
  exact sum_nonneg fun i _ => ((ht.expansion x).frame.mass_pos ht i).le

theorem size_pos {x : A} (n : x ≠ 0) : 0 < ht.size x := by
  have h : ht.rangeProj x ≠ 0 := fun e => n (by
    have a := ht.range_mul x
    rw [e,zero_mul] at a
    exact a.symm)
  exact Complex.zero_lt_real.mp (by rw [ht.size_cast]
                                    exact ht.positive_projection (ht.range_projection _) h)

theorem size_star (x : A) : ht.size (star x) = ht.size x := by
  rw [size,ht.range_star,ht.size_eq,PartialFrame.initial,map_sum,Complex.re_sum]
  rfl

theorem size_projection {p : A} (hp : IsStarProjection p) : ht.size p = (t p).re := by
  rw [size,ht.range_eq hp]

theorem size_smul {r : ℂ} (n : r ≠ 0) (x : A) : ht.size (r • x) = ht.size x := by
  rw [size,ht.range_smul n,size]

theorem size_zero : ht.size 0 = 0 := by rw [size,ht.range_zero,map_zero,Complex.zero_re]

end IsPositiveTrace
end CatLib
