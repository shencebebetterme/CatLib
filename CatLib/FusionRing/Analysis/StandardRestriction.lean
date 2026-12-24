/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 20:42:37 +08:00
-/
module

public import CatLib.FusionRing.Analysis.StandardAtoms

/-! # Restriction to atoms of intrinsic weight

On these atoms the standard transform agrees with the given one.
Under the endpoint bound every support minimizer is supported there.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionBialgebra
open scoped Classical ComplexOrder
open Finset
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {I A : Type*} [Fintype I] [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    {P : FusionBialgebra I A} {x y : I → ℂ}

theorem standard_fourier (hx : Function.support x ⊆ P.standardAtoms) :
    P.standard.fourier x = P.fourier x := by
  rw [expand_points x,map_sum,map_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases e : x i = 0
  · rw [e,zero_smul]
    simp
  rw [map_smul,map_smul,P.standard.fourier_point,P.fourier_point,P.standard_atom,
    P.standard_weight,show P.fusionBasis.dimension i = P.weight i from hx e]

theorem standard_inverse {q : A} (h : Function.support (P.standard.fourier.symm q) ⊆
    P.standardAtoms) : P.standard.fourier.symm q = P.fourier.symm q :=
  P.fourier.eq_symm_apply.mpr (by rw [← standard_fourier h,LinearEquiv.apply_symm_apply])

theorem standard_size (hx : Function.support x ⊆ P.standardAtoms) :
    P.standard.size x = P.size x := by
  rw [size,size,P.standard.lpNorm_one,P.lpNorm_one]
  refine sum_congr rfl fun i _ => ?_
  by_cases e : x i = 0
  · simp [supportProj,indicator,e]
  rw [measure,measure,P.standard_weight,show P.fusionBasis.dimension i = P.weight i from hx e]

theorem standard_adjoint (P : FusionBialgebra I A) (x : I → ℂ) :
    P.standard.adjoint x = P.adjoint x := by
  ext1 i
  rw [P.standard.adjoint_apply,P.adjoint_apply]
  rfl

theorem standard_biprojection (hx : Function.support x ⊆ P.standardAtoms)
    (h : P.standard.Biprojection x) : P.Biprojection x := by
  refine ⟨h.projection,h.nonzero,?_⟩
  rw [← standard_fourier hx]
  exact h.image

theorem standard_dualProj (hx : Function.support x ⊆ P.standardAtoms) :
    P.standard.dualProj x = P.dualProj x := by
  rw [dualProj,dualProj,standard_size hx,standard_fourier hx]

variable [FiniteDimensional ℂ A]

theorem Minimizer.standard_support (h : P.Minimizer x) (hb : P.transform.Bound 1) :
    Function.support x ⊆ P.standardAtoms := by
  let f i := ‖x i‖ * (P.weight i * P.fusionBasis.dimension i)
  have le (i : I) (_ : i ∈ univ) : f i ≤ P.measure i * ‖x i‖ := by
    rw [mul_comm (P.measure i),measure,sq]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have m := (P.fourier_bound_iff _).mp hb i
    rw [one_mul] at m
    exact mul_le_mul_of_nonneg_left m (P.weight_pos _).le
  have e : ∑ i, f i = ∑ i, P.measure i * ‖x i‖ := by
    apply le_antisymm (sum_le_sum le)
    rw [← P.lpNorm_one,← h.forward hb]
    conv_lhs => rw [expand_points x,map_sum]
    refine (P.trace_positive.schatten_sum _ _ (by simp)).trans_eq ?_
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul,P.fourier_point,P.trace_positive.schatten_smul (by simp),
      P.trace_positive.schatten_smul (by simp),Complex.norm_of_nonneg (P.weight_pos i).le,P.atom_op]
  intro i hi
  have a := (sum_eq_sum_iff_of_le le).mp e i (mem_univ _)
  rw [mul_comm (P.measure _),measure,sq] at a
  exact mul_left_cancel₀ (P.weight_pos i).ne' (mul_left_cancel₀ (norm_ne_zero_iff.mpr hi) a)

theorem Minimizer.standard (h : P.Minimizer x) (hb : P.transform.Bound 1) :
    P.standard.Minimizer x := by
  have hs := h.standard_support hb
  have eq {s t : A →ₗ[ℂ] ℂ} (a : IsPositiveTrace s) (b : IsPositiveTrace t) (e : s = t) :
      a.size = b.size := by subst t; rfl
  rw [Minimizer,standard_size hs,standard_fourier hs,
    eq P.standard.trace_positive P.trace_positive P.standard_trace]
  exact h

namespace DualSchur
variable (h : P.DualSchur)
include h

theorem standard_convolution (hx : Function.support x ⊆ P.standardAtoms)
    (hy : Function.support y ⊆ P.standardAtoms) :
    P.standard.convolution x y = P.convolution x y := by
  apply P.fourier.injective
  rw [← standard_fourier (h.standard_closed.convolution hx hy),P.standard.fourier_convolution,
    standard_fourier hx,standard_fourier hy,P.fourier_convolution]

theorem standard_rightShift (hx : Function.support x ⊆ P.standardAtoms)
    (hy : Function.support y ⊆ P.standardAtoms) (s : P.standard.RightShift x y) :
    P.RightShift x y := by
  refine ⟨standard_biprojection hx s.base,s.projection,?_,?_⟩
  · rw [← standard_size hx,← standard_size hy,s.mass]
  rw [← h.standard_convolution hx hy,← standard_size hx,s.fixed]

end DualSchur

omit [FiniteDimensional ℂ A] in
theorem standard_dualShift {q : A} (hx : Function.support x ⊆ P.standardAtoms)
    (s : P.standard.DualShift x q) : P.DualShift x q := by
  have hb := standard_biprojection hx s.base
  refine ⟨hb,s.projection,?_,(dual_fixed_iff hb).mpr ?_⟩
  · simpa only [P.standard_trace,standard_dualProj hx] using s.mass
  rw [← standard_inverse (s.support.trans hx)]
  exact s.support

end CatLib.FusionBialgebra
