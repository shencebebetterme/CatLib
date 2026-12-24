/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 20:30:08 +08:00
-/
module

public import CatLib.LinearAlgebra.SchattenBasic

/-! # The tracial operator norm

The largest singular value is the norm of left multiplication in
the Hilbert–Schmidt metric. In particular it is submultiplicative.
We also obtain the trace-norm product bound at two.
-/

@[expose] public section
noncomputable section
namespace CatLib.IsPositiveTrace
open Finset
open scoped Classical ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    {t : A →ₗ[ℂ] ℂ} (ht : IsPositiveTrace t) [FiniteDimensional ℂ A]

omit [FiniteDimensional ℂ A] in
theorem compression_nonneg (ht : IsPositiveTrace t) {p : A} (hp : IsStarProjection p) (x : A) :
    0 ≤ (t (star x * p * x)).re := by
  have h := ht.square_re (p * x)
  rwa [star_mul,show star p = _ from hp.isSelfAdjoint,mul_assoc,← mul_assoc p,
    hp.isIdempotentElem.eq,← mul_assoc] at h

theorem schatten_left (x y : A) :
    ht.schatten (1/2) (x*y) ≤ ht.schatten 0 x * ht.schatten (1/2) y := by
  apply le_of_sq_le_sq _ (mul_nonneg (ht.schatten_nonneg _ _) (ht.schatten_nonneg _ _))
  rw [ht.schatten_two,mul_pow,ht.schatten_two,star_mul,mul_assoc,← mul_assoc (star x),
    ← mul_assoc]
  let D := ht.expansion x
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (ht.compression_le D.frame.initial_projection y)
    (sq_nonneg (ht.schatten 0 x)))
  have e : star x*x = ∑ i, (star (D.coeff i)*D.coeff i) • D.frame.source i :=
    (congrArg (fun z => star z * z) D.combine.symm).trans (D.frame.combine_mul _ _)
  rw [e,PartialFrame.initial]
  simp only [mul_sum,sum_mul,map_sum,Complex.re_sum,smul_mul_assoc,mul_smul_comm,
    map_smul,smul_eq_mul,Complex.star_def,← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq,D.norm_coeff,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]
  refine sum_le_sum fun i _ => ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (D.pos i).le (ht.singular_le x i) 2)
    (ht.compression_nonneg (D.frame.source_projection i) y)

theorem schatten_right (x y : A) :
    ht.schatten (1/2) (x*y) ≤ ht.schatten (1/2) x * ht.schatten 0 y := by
  have a := ht.schatten_left (star y) (star x)
  rwa [← star_mul,ht.schatten_star (by norm_num),ht.schatten_star (by simp),
    ht.schatten_star (by norm_num),mul_comm] at a

theorem op_le_iff_left {x : A} {C : ℝ} (hC : 0 ≤ C) :
    ht.schatten 0 x ≤ C ↔ ∀ y, ht.schatten (1/2) (x*y) ≤ C * ht.schatten (1/2) y :=
  ⟨fun h y => (ht.schatten_left x y).trans (mul_le_mul_of_nonneg_right h
    (ht.schatten_nonneg _ _)),ht.op_le_of_left hC⟩

theorem op_mul (x y : A) :
    ht.schatten 0 (x*y) ≤ ht.schatten 0 x * ht.schatten 0 y := by
  apply ht.op_le_of_left (mul_nonneg (ht.schatten_nonneg _ _) (ht.schatten_nonneg _ _))
  intro z
  rw [mul_assoc,mul_assoc]
  exact (ht.schatten_left x (y*z)).trans
    (mul_le_mul_of_nonneg_left (ht.schatten_left _ _) (ht.schatten_nonneg _ _))

theorem eigen_le_op {x y : A} (ny : y ≠ 0) {c : ℂ} (h : x*y = c • y) :
    ‖c‖ ≤ ht.schatten 0 x := by
  have a := ht.op_mul x y
  rw [h,ht.schatten_smul (by simp)] at a
  exact le_of_mul_le_mul_right a (ht.schatten_pos 0 ny)

theorem schatten_one_mul (x y : A) :
    ht.schatten 1 (x*y) ≤ ht.schatten (1/2) x * ht.schatten (1/2) y := by
  apply ht.schatten_le_mul (by simp)
    (mul_nonneg (ht.schatten_nonneg _ _) (ht.schatten_nonneg _ _))
  intro z hz
  rw [mul_assoc]
  rw [sub_self] at hz
  have a := ht.holder_mul (a := 1/2) (by norm_num) x (y*z)
  rw [show (1:ℝ) - 1/2 = 1/2 by norm_num] at a
  exact a.trans (mul_le_mul_of_nonneg_left ((ht.schatten_right _ _).trans
    (mul_le_of_le_one_right (ht.schatten_nonneg _ _) hz)) (ht.schatten_nonneg _ _))

theorem schatten_sum {I : Type*} (s : Finset I) (f : I → A)
    {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    ht.schatten a (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ht.schatten a (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [ht.schatten_zero ha]
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (ht.schatten_add ha _ _).trans (add_le_add le_rfl ih)

end CatLib.IsPositiveTrace
