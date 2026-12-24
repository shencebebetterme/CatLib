/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 21:13:41 +08:00
-/
module

public import CatLib.LinearAlgebra.UnitarySpan
public import CatLib.LinearAlgebra.OperatorSquare
public import CatLib.LinearAlgebra.NormalFrame
public import CatLib.LinearAlgebra.PositiveSlice

/-! # The norm of a positive unital map

A finite-dimensional Russo–Dye argument. On a unitary element the
defect of the image is a sum of compressions of the images of the
spectral projections. Thus positivity on projections suffices.
-/

@[expose] public section
noncomputable section
namespace CatLib
open scoped Classical ComplexOrder
open Finset
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
attribute [local irreducible] IsPositiveTrace.schatten
variable {I A B : Type*} [Fintype I]
    [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    [Ring B] [Algebra ℂ B] [StarRing B] [StarModule ℂ B]
    {t : A →ₗ[ℂ] ℂ} {u : B →ₗ[ℂ] ℂ}

omit [Algebra ℂ A] [StarModule ℂ A] in
theorem IsStarSquare.compress {a : A} (ha : IsStarSquare a) (b : A) :
    IsStarSquare (star b * a * b) := by
  obtain ⟨v,rfl⟩ := ha
  exact ⟨v*b,by rw [star_mul]; simp only [mul_assoc]⟩

namespace IsPositiveTrace

theorem sum_squares [FiniteDimensional ℂ A] (ht : IsPositiveTrace t)
    (f : I → A) (h : ∀ i, IsStarSquare (f i)) : IsStarSquare (∑ i, f i) := by
  choose v hv using (show ∀ i, ∃ w, f i = star w * w from h)
  simp_rw [hv]
  exact ht.square_sum v

omit [StarModule ℂ A] in
theorem unital_defect (f : I → A) (c : I → ℂ) (x : A)
    (u : ∑ i, f i = 1) (p : ∑ i, c i • f i = x)
    (q : ∑ i, star (c i) • f i = star x)
    (r : ∑ i, (star (c i)*c i) • f i = 1) :
    ∑ i, ((star (c i) • (1 : A)) - star x) * f i * (c i • (1 : A) - x) =
      1 - star x*x := by
  have a (i : I) :
      ((star (c i) • (1 : A)) - star x) * f i * (c i • (1 : A) - x) =
        ((star (c i)*c i) • f i - star x * (c i • f i)) -
        ((star (c i) • f i) * x - star x * f i * x) := by
    rw [sub_mul,smul_mul_assoc,one_mul,mul_sub,sub_mul,sub_mul,mul_smul_comm,mul_one,
      mul_smul_comm,mul_one,mul_smul_comm,smul_smul,mul_comm (c i)]
  simp only [a,sum_sub_distrib,← mul_sum,← sum_mul,r,p,q,u,mul_one,sub_self,sub_zero]

variable [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]
    (ht : IsPositiveTrace t) (hu : IsPositiveTrace u) (T : A →ₗ[ℂ] B)
    (one : T 1 = 1)
    (pos : ∀ p, IsStarProjection p → IsStarSquare (T p))
include one pos ht

include hu in
theorem unitary_defect (x : A) (l : star x*x = 1) (r : x*star x = 1) :
    IsStarSquare (1 - star (T x)*T x) := by
  obtain ⟨J,_,F,c,hF,hx⟩ := ht.normal_frame (show Commute (star x) x from l.trans r.symm)
  have hs (i : J) : F.source i = F.vec i := by
    rw [PartialFrame.source,show star (F.vec i) = _ from (hF i).isSelfAdjoint,
      (hF i).isIdempotentElem.eq]
  have e : ∑ i, F.vec i = 1 := by
    have a : x * F.initial = x := by rw [← hx,F.combine_initial]
    have b : F.initial = 1 := by
      calc
        _ = (star x * x) * F.initial := by rw [l,one_mul]
        _ = _ := by rw [mul_assoc,a,l]
    simpa only [PartialFrame.initial,hs] using b
  have m := F.combine_mul c c
  rw [hx,l] at m
  let f := fun i => T (F.vec i)
  have v : ∑ i, f i = 1 := by simp only [f,← map_sum,e,one]
  have w : ∑ i, c i • f i = T x := by
    rw [← hx,PartialFrame.combine_eq,map_sum]
    simp only [map_smul,f]
  have s : ∑ i, star (c i) • f i = star (T x) := by
    rw [← w,star_sum]
    exact sum_congr rfl fun i _ => by rw [star_smul,(pos _ (hF i)).star_eq]
  have d : ∑ i, (star (c i)*c i) • f i = 1 := by
    simpa only [hs,f,one,map_sum,map_smul] using (congrArg T m).symm
  rw [← unital_defect f c _ v w s d]
  apply hu.sum_squares
  intro i
  simpa only [star_sub,star_smul,star_one] using
    (pos _ (hF i)).compress (c i • (1 : B) - T x)

theorem positive_contraction (x : A) : hu.schatten 0 (T x) ≤ ht.schatten 0 x := by
  apply ht.op_of_unitary hu T _ x
  intro z l r
  rw [hu.op_iff_square zero_le_one,one_pow,Complex.ofReal_one,one_smul]
  exact ht.unitary_defect hu T one pos z l r

omit pos in
theorem positive_iff_contraction (hs : ∀ x, T (star x) = star (T x)) :
    (∀ x, IsStarSquare (T (star x*x))) ↔
      ∀ x, hu.schatten 0 (T x) ≤ ht.schatten 0 x := by
  constructor
  · intro h
    apply ht.positive_contraction hu T one
    intro p hp
    simpa only [show star p = _ from hp.isSelfAdjoint,hp.isIdempotentElem.eq] using h p
  intro h x
  let D := ht.spectralResolution (show star (star x*x) = _ by rw [star_mul,star_star])
  rw [D.spectral_sum,map_sum]
  apply hu.sum_squares
  intro i
  rw [map_smul]
  apply IsStarSquare.smul _ (Complex.zero_le_real.mpr (ht.value_nonneg D i))
  have a := (h _).trans (ht.op_projection_le (D.projection i).one_sub)
  have b := hu.square_complement (by
    rw [← hs,show star (1 - D.proj i) = _ from (D.projection i).one_sub.isSelfAdjoint]) a
  rwa [map_sub,one,sub_sub_cancel] at b

end IsPositiveTrace
end CatLib
