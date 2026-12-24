/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 20:37:52 +08:00
-/
module

public import CatLib.LinearAlgebra.ProjectionTrace

/-! # Equality in the trace-norm bound detects positivity

In a finite-dimensional algebra with faithful trace, an element is
a square precisely when the real part of its trace is its one-norm.
-/

@[expose] public section
noncomputable section
namespace CatLib
open scoped Classical ComplexOrder
open Finset
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {A : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    {t : A →ₗ[ℂ] ℂ} (ht : IsPositiveTrace t) [FiniteDimensional ℂ A]

namespace IsPositiveTrace

theorem trace_norm_le (x : A) : ‖t x‖ ≤ ht.schatten 1 x := by
  have e := ht.holder_mul (a := 1) (by simp) x 1
  rw [sub_self,mul_one] at e
  exact e.trans (mul_le_of_le_one_right (ht.schatten_nonneg _ _)
    (ht.op_projection_le ⟨one_mul _,star_one _⟩))

theorem re_le_schatten (x : A) : (t x).re ≤ ht.schatten 1 x :=
  (Complex.re_le_norm _).trans (ht.trace_norm_le _)

theorem schatten_square (x : A) :
    ht.schatten 1 (star x*x) = (t (star x*x)).re := by
  refine le_antisymm ((ht.schatten_one_mul _ _).trans_eq ?_) (ht.re_le_schatten _)
  rw [ht.schatten_star (by norm_num),← sq,ht.schatten_two]

omit [FiniteDimensional ℂ A] in
theorem re_partial_iff (ht : IsPositiveTrace t) {x : A} (h : x * star x * x = x) :
    (t x).re = (t (star x*x)).re ↔ star x * x = x := by
  have e : star (star x*x) = star x*x := by rw [star_mul,star_star]
  have l : star x * x * (star x * x) = star x * x := by
    rw [mul_assoc,← mul_assoc x,h]
  have a : t (star x * x * x) = t x := by rw [ht.1,← mul_assoc,h]
  refine ⟨fun t' => ht.eq_of_re_pair ?_,fun t' => by rw [t']⟩
  rw [e,l,a,t',two_mul]

theorem schatten_one_eq_re {x : A} : ht.schatten 1 x = (t x).re ↔ ∃ y, x = star y * y := by
  refine ⟨?_,fun ⟨y,e⟩ => by rw [e,ht.schatten_square]⟩
  intro e
  let D := ht.expansion x
  have d : (t x).re = ∑ i, D.value i * (t (D.frame.vec i)).re := by
    calc
      _ = (t (D.frame.combine D.coeff)).re := by rw [D.combine]
      _ = _ := by
        simp only [PartialFrame.combine_eq,map_sum,map_smul,smul_eq_mul,Complex.re_sum,
          SingularExpansion.coeff,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
          zero_mul,sub_zero]
  have le (i : D.Index) : (t (D.frame.vec i)).re ≤ D.frame.mass t i := by
    refine (ht.re_le_schatten _).trans_eq ?_
    rw [ht.schatten_partial (D.frame.partial_iso _) (D.frame.nonzero _) (by simp),Real.rpow_one]
    rfl
  have eq (i : D.Index) : D.frame.source i = D.frame.vec i := by
    have u := e.symm
    rw [d,ht.schatten_one] at u
    have k (j : D.Index) (_ : j ∈ univ) :
        D.value j * (t (D.frame.vec j)).re ≤ D.frame.mass t j * D.value j := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (le j) (D.pos _).le
    have s := (sum_eq_sum_iff_of_le k).mp u i (mem_univ _)
    rw [mul_comm] at s
    exact (ht.re_partial_iff (D.frame.partial_iso _)).mp (mul_right_cancel₀ (D.pos i).ne' s)
  refine ⟨D.frame.combine (fun i => (Real.sqrt (D.value i) : ℂ)),?_⟩
  rw [D.frame.combine_mul]
  refine D.combine.symm.trans ?_
  rw [D.frame.combine_eq]
  refine sum_congr rfl fun i _ => ?_
  rw [eq,Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,
    Real.mul_self_sqrt (D.pos i).le]
  rfl

end IsPositiveTrace
end CatLib
