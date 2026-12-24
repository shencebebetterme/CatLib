/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 21:02:44 +08:00
-/
module

public import CatLib.LinearAlgebra.JointSpectrum
public import CatLib.LinearAlgebra.ProjectionTrace

/-! # Projection expansions of normal elements

Diagonalize the commuting real and imaginary parts. Discarding zero
intersections gives a partial frame of projections, so every Schatten
norm can be computed in this expansion.
-/

@[expose] public section
noncomputable section
namespace CatLib
open Finset
open scoped Classical ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
variable {I A : Type*} [Fintype I] [Ring A] [StarRing A]

namespace ProjectionFamily
variable (D : ProjectionFamily I A)

abbrev Active := {i // D.proj i ≠ 0}

def frame : PartialFrame D.Active A where
  vec i := D.proj i
  nonzero i := i.property
  partial_iso i := by
    rw [show star (D.proj i) = _ from (D.projection _).isSelfAdjoint,
      (D.projection _).isIdempotentElem.eq,(D.projection _).isIdempotentElem.eq]
  left := by
    intro i j h
    rw [show star (D.proj i) = _ from (D.projection _).isSelfAdjoint]
    exact D.orthogonal fun e => h (Subtype.ext e)
  right := by
    intro i j h
    rw [show star (D.proj j) = _ from (D.projection _).isSelfAdjoint]
    exact D.orthogonal fun e => h (Subtype.ext e)

theorem combine [Algebra ℂ A] (c : I → ℂ) :
    D.frame.combine (fun i => c i) = ∑ i, c i • D.proj i := by
  have h := Fintype.sum_subtype_add_sum_subtype (fun i => D.proj i ≠ 0)
    (fun i => c i • D.proj i)
  rw [sum_eq_zero (s := univ (α := {i // ¬ D.proj i ≠ 0}))
    (fun i _ => by rw [not_ne_iff.mp i.property,smul_zero]),add_zero] at h
  exact h

end ProjectionFamily

variable [Algebra ℂ A] [StarModule ℂ A]

omit [StarModule ℂ A] in
theorem split_star (x : A) : x = (1/2 : ℂ) • (x + star x) +
    (Complex.I/2) • (Complex.I • (star x - x)) := by
  rw [smul_smul,div_mul_eq_mul_div,Complex.I_mul_I]
  module

omit [Algebra ℂ A] [StarModule ℂ A] in
theorem split_star_fst (x : A) : star (x + star x) = x + star x := by
  rw [star_add,star_star,add_comm]

theorem split_star_snd (x : A) :
    star (Complex.I • (star x - x)) = Complex.I • (star x - x) := by
  rw [star_smul,Complex.star_def,Complex.conj_I,star_sub,star_star,neg_smul,← smul_neg,neg_sub]

namespace IsPositiveTrace
variable {t : A →ₗ[ℂ] ℂ} (ht : IsPositiveTrace t) [FiniteDimensional ℂ A] {x : A}
include ht

theorem normal_frame (hx : Commute (star x) x) :
    ∃ (J : Type) (_ : Fintype J) (F : PartialFrame J A) (c : J → ℂ),
      (∀ i, IsStarProjection (F.vec i)) ∧ F.combine c = x := by
  let D := ht.spectralResolution (split_star_fst x)
  let E := ht.spectralResolution (split_star_snd x)
  have h : Commute (x + star x) (Complex.I • (star x - x)) :=
    ((hx.symm.sub_right (Commute.refl _)).add_left
      ((Commute.refl _).sub_right hx)).smul_right _
  let H := D.joint E h
  refine ⟨H.Active,inferInstance,H.frame,
    fun i => (1/2 : ℂ) * D.value i.val.1 + (Complex.I/2) * E.value i.val.2,
    fun i => H.projection _,?_⟩
  exact (H.combine (fun ij => (1/2 : ℂ) * D.value ij.1 + (Complex.I/2) * E.value ij.2)).trans
    ((D.joint_expand E h _ _).symm.trans (split_star x).symm)

theorem projection_frame_one (F : PartialFrame I A) (c : I → ℂ)
    (h : ∀ i, IsStarProjection (F.vec i)) :
    ht.schatten 1 (F.combine c) = ∑ i, ‖c i‖ * (t (F.vec i)).re := by
  rw [ht.schatten_combine (by simp),WeightedLp.lp_one]
  exact sum_congr rfl fun i _ => by
    rw [PartialFrame.mass,PartialFrame.source,
      show star (F.vec i) = _ from (h i).isSelfAdjoint,(h i).isIdempotentElem.eq,mul_comm]

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B] [FiniteDimensional ℂ B]
    {u : B →ₗ[ℂ] ℂ} (hu : IsPositiveTrace u) (T : A →ₗ[ℂ] B) {C : ℝ}
attribute [local irreducible] schatten

theorem normal_bound
    (h : ∀ p, IsStarProjection p → hu.schatten 1 (T p) ≤ C * (t p).re)
    (hx : Commute (star x) x) : hu.schatten 1 (T x) ≤ C * ht.schatten 1 x := by
  obtain ⟨J,_,F,c,hF,rfl⟩ := ht.normal_frame hx
  rw [ht.projection_frame_one F c hF,PartialFrame.combine_eq,map_sum,mul_sum]
  apply (hu.schatten_sum _ _ (by simp)).trans
  refine sum_le_sum fun i _ => ?_
  rw [map_smul,hu.schatten_smul (by simp),mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (h _ (hF i)) (norm_nonneg _)

theorem bound_of_normal (p : 0 ≤ C)
    (h : ∀ y, Commute (star y) y → hu.schatten 1 (T y) ≤ C * ht.schatten 1 y)
    (x : A) : hu.schatten 1 (T x) ≤ 2 * C * ht.schatten 1 x := by
  have l := h _ (show Commute (star (x + star x)) (x + star x) by
    rw [split_star_fst])
  have r := h _ (show Commute (star (Complex.I • (star x - x))) (Complex.I • (star x - x)) by
    rw [split_star_snd])
  have a := ht.schatten_add (by simp : (1:ℝ) ∈ Set.Icc 0 1) x (star x)
  rw [ht.schatten_star (by simp)] at a
  have b : ht.schatten 1 (Complex.I • (star x - x)) ≤ ht.schatten 1 x + ht.schatten 1 x := by
    rw [ht.schatten_smul (by simp),Complex.norm_I,one_mul,sub_eq_add_neg]
    refine (ht.schatten_add (by simp) _ _).trans_eq ?_
    rw [ht.schatten_star (by simp),← neg_one_smul ℂ x,ht.schatten_smul (by simp),
      norm_neg,norm_one,one_mul]
  conv_lhs => rw [split_star x,map_add,map_smul,map_smul]
  apply (hu.schatten_add (by simp) _ _).trans
  rw [hu.schatten_smul (by simp),hu.schatten_smul (by simp),norm_div,norm_div,Complex.norm_I,
    norm_one,show ‖(2:ℂ)‖ = 2 by norm_num]
  linarith [l.trans (mul_le_mul_of_nonneg_left a p),r.trans (mul_le_mul_of_nonneg_left b p)]

end IsPositiveTrace
end CatLib
