/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 20:26:20 +08:00
-/
module

public import CatLib.LinearAlgebra.TraceSupport

/-! # Trace, Hilbert–Schmidt and operator norm formulas -/

@[expose] public section
noncomputable section
namespace CatLib
open Finset WeightedLp
open scoped Classical ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
variable {I A : Type*}

theorem WeightedLp.lp_two_sq {E : Type*} [NormedAddCommGroup E] [Fintype I]
    {w : I → ℝ} (hw : ∀ i, 0 < w i) (f : I → E) :
    lp w (1/2) f ^ 2 = ∑ i, w i * ‖f i‖ ^ 2 := by
  rw [lp,ite_eq_right (by norm_num),one_div,inv_inv]
  have n : 0 ≤ ∑ i, w i * ‖f i‖ ^ (2 : ℝ) :=
    sum_nonneg fun i _ => mul_nonneg (hw i).le (Real.rpow_nonneg (norm_nonneg _) _)
  simpa using Real.rpow_inv_natCast_pow (n := 2) n (by decide)

variable [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    {t : A →ₗ[ℂ] ℂ} (ht : IsPositiveTrace t) [FiniteDimensional ℂ A]

namespace PartialFrame
omit [StarModule ℂ A] [Algebra ℂ A] [FiniteDimensional ℂ A] in
def single {x : A} (h : x * star x * x = x) (n : x ≠ 0) : PartialFrame Unit A where
  vec _ := x
  nonzero _ := n
  partial_iso _ := h
  left := fun i j e => (e (Subsingleton.elim i j)).elim
  right := fun i j e => (e (Subsingleton.elim i j)).elim

omit [StarModule ℂ A] [FiniteDimensional ℂ A] in
theorem single_combine {x : A} (h : x * star x * x = x) (n : x ≠ 0) :
    (single h n).combine 1 = x := by simp [combine_eq,single]

end PartialFrame

namespace IsPositiveTrace

theorem schatten_partial {x : A} (h : x * star x * x = x) (n : x ≠ 0)
    {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    ht.schatten a x = (t (star x*x)).re ^ a := by
  conv_lhs => rw [← PartialFrame.single_combine h n,ht.schatten_combine ha,lp]
  split
  · rename_i e; simp [e]
  simp [PartialFrame.mass,PartialFrame.source,PartialFrame.single]

theorem schatten_projection {p : A} (h : IsStarProjection p)
    {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (pa : 0 < a) :
    ht.schatten a p = (t p).re ^ a := by
  by_cases n : p = 0
  · rw [n,ht.schatten_zero ha,map_zero,Complex.zero_re,Real.zero_rpow pa.ne']
  have a : star p * p = p := by rw [show star p = _ from h.isSelfAdjoint,h.isIdempotentElem.eq]
  rw [ht.schatten_partial (by rw [mul_assoc,a,h.isIdempotentElem.eq]) n ha,a]

theorem op_projection_le {p : A} (h : IsStarProjection p) : ht.schatten 0 p ≤ 1 := by
  by_cases n : p = 0
  · rw [n,ht.schatten_zero (by simp)]; exact zero_le_one
  have a : p * star p * p = p := by
    rw [show star p = _ from h.isSelfAdjoint,h.isIdempotentElem.eq,h.isIdempotentElem.eq]
  rw [ht.schatten_partial a n (by simp),Real.rpow_zero]

theorem schatten_one (x : A) : ht.schatten 1 x =
    ∑ i, (ht.expansion x).frame.mass t i * (ht.expansion x).value i := by
  simp only [schatten,lp_one,SingularExpansion.norm_coeff]

theorem schatten_two (x : A) :
    ht.schatten (1/2) x ^ 2 = (t (star x*x)).re := by
  let D := ht.expansion x
  rw [schatten,lp_two_sq (D.frame.mass_pos ht)]
  conv_rhs => rw [← D.combine,D.frame.pairing ht,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [D.norm_coeff,SingularExpansion.coeff,Complex.star_def,Complex.conj_ofReal,
    ← Complex.ofReal_mul,← Complex.ofReal_mul,Complex.ofReal_re,sq,mul_assoc]

theorem schatten_two_cast (x : A) :
    ((ht.schatten (1/2) x ^ 2 : ℝ) : ℂ) = t (star x * x) := by
  rw [ht.schatten_two]
  exact Complex.ext rfl (Complex.nonneg_iff.mp (ht.square_nonneg x)).2

theorem op_le_iff {x : A} {C : ℝ} (hC : 0 ≤ C) :
    ht.schatten 0 x ≤ C ↔ ∀ i, (ht.expansion x).value i ≤ C := by
  rw [schatten,lp_zero,pi_norm_le_iff_of_nonneg hC]
  simp_rw [SingularExpansion.norm_coeff]

theorem singular_le (x : A) (i : (ht.expansion x).Index) :
    (ht.expansion x).value i ≤ ht.schatten 0 x :=
  (ht.op_le_iff (ht.schatten_nonneg 0 x)).mp le_rfl i

theorem op_le_of_left {x : A} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ y, ht.schatten (1/2) (x*y) ≤ C * ht.schatten (1/2) y) :
    ht.schatten 0 x ≤ C := by
  rw [ht.op_le_iff hC]
  intro i
  let D := ht.expansion x
  let F := D.frame
  have E : ht.schatten (1/2) (F.source i) = ht.schatten (1/2) (F.vec i) := by
    rw [ht.schatten_projection (F.source_projection i) (by norm_num) (by norm_num),
      ht.schatten_partial (F.partial_iso i) (F.nonzero i) (by norm_num)]
    rfl
  have a := h (D.frame.source i)
  have v := D.frame.combine_source D.coeff i
  rw [D.combine] at v
  rw [v,ht.schatten_smul (by norm_num),D.norm_coeff,E] at a
  exact le_of_mul_le_mul_right a (ht.schatten_pos _ (F.nonzero _))

theorem schatten_two_le (x : A) :
    ht.schatten (1/2) x ^ 2 ≤ ht.schatten 0 x * ht.schatten 1 x := by
  rw [ht.schatten_two]
  exact (Complex.re_le_norm _).trans (by simpa using ht.holder (a := 0) (by simp) x x)

end IsPositiveTrace
end CatLib
