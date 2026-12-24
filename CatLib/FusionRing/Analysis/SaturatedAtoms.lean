/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 20:51:42 +08:00
-/
module

public import CatLib.FusionRing.Analysis.DualTranslation

/-! # The atoms maximizing a projection coefficient form a fusion subalgebra

A maximizing coefficient gives a common eigenvector for the corresponding
atom. The product of two such atoms still acts on the same line.
The triangle inequality and the intrinsic dimension formula force each
summand of their product to attain the same bound.
-/

@[expose] public section
noncomputable section
namespace CatLib
open scoped Classical ComplexOrder
open Finset
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
variable {I A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    [FiniteDimensional ℂ A] {p q : A}

theorem IsPositiveTrace.projection_eigen {t : A →ₗ[ℂ] ℂ} (ht : IsPositiveTrace t)
    (hq : IsStarProjection q) {x : A} {c : ℂ}
    (h : t (q*x) = c * t q) (hc : ht.schatten 0 x ≤ ‖c‖) : x*q = c • q := by
  have e : t (star q * (x*q)) = c * t q := by
    rw [show star q = _ from hq.isSelfAdjoint,← mul_assoc,ht.1,← mul_assoc,hq.isIdempotentElem.eq,h]
  have v := pow_le_pow_left₀ (ht.schatten_nonneg _ _) ((ht.schatten_left x q).trans
    (mul_le_mul_of_nonneg_right hc (ht.schatten_nonneg _ _))) 2
  rw [mul_pow,ht.schatten_two,ht.schatten_two_projection hq] at v
  symm
  apply ht.eq_of_re_pair
  rw [star_smul,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,smul_smul,
    show star q*q = q by
      rw [show star q = _ from hq.isSelfAdjoint,hq.isIdempotentElem.eq],
    map_smul,map_smul,e,smul_eq_mul,smul_eq_mul,← mul_assoc (star c),Complex.star_def,
    ← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  linarith

namespace FusionBialgebra
variable [Fintype I] {P : FusionBialgebra I A}
local notation "t" => P.trace
local notation "F" => P.fourier.symm
local notation "d" => P.fusionBasis.dimension
local notation "w" => P.weight

namespace DualSchur
variable (h : P.DualSchur) (hq : IsStarProjection q) (nq : q ≠ 0)
include hq

omit [FiniteDimensional ℂ A] in
theorem trace_atom_norm (P : FusionBialgebra I A) (i : I) :
    ‖P.trace (q * P.atom i)‖ = ‖P.fourier.symm q i‖ * P.weight i := by
  have a := P.trace_atom q i
  rw [show star q = _ from hq.isSelfAdjoint] at a
  rw [a,norm_mul,norm_star,Complex.norm_of_nonneg (P.weight_pos i).le]

theorem trace_atom_le (P : FusionBialgebra I A) (i : I) :
    ‖P.trace (q * P.atom i)‖ ≤ (P.trace q).re * P.fusionBasis.dimension i := by
  have a := P.trace_positive.holder_mul (a := 1) (by simp) q (P.atom i)
  rwa [sub_self,P.trace_positive.schatten_one_projection hq,P.atom_op] at a

include h nq

theorem saturated_standard : P.saturatedAtoms q ⊆ P.standardAtoms := by
  intro i hi
  have a := trace_atom_le hq P i
  rw [trace_atom_norm hq,show ‖F q i‖ = _ from hi] at a
  exact le_antisymm (h.dimension_le i)
    (le_of_mul_le_mul_left a (Complex.pos_iff.mp (P.trace_positive.positive_projection hq nq)).1)

theorem saturated_eigen {i : I} (hi : i ∈ P.saturatedAtoms q) :
    ∃ c : ℂ, ‖c‖ = d i ∧ P.atom i * q = c • q := by
  have a := P.trace_positive.positive_projection hq nq
  let c := t (q * P.atom i) / t q
  have nc : ‖c‖ = d i := by
    unfold c
    rw [norm_div,norm_eq_re a.le,trace_atom_norm hq,
      show ‖F q i‖ = (t q).re from hi,show d i = w i from h.saturated_standard hq nq hi,
      mul_div_cancel_left₀ _ (Complex.pos_iff.mp a).1.ne']
  exact ⟨c,nc,P.trace_positive.projection_eigen hq (div_mul_cancel₀ _ a.ne').symm
    (by rw [P.atom_op,nc])⟩

theorem saturated_mul {i j : I} (hi : i ∈ P.saturatedAtoms q) (hj : j ∈ P.saturatedAtoms q) :
    ‖t (q * (P.atom i * P.atom j))‖ = (t q).re * (d i * d j) := by
  obtain ⟨c,nc,ec⟩ := h.saturated_eigen hq nq hi
  obtain ⟨b,nb,eb⟩ := h.saturated_eigen hq nq hj
  rw [P.trace_positive.1,mul_assoc,eb,mul_smul_comm,ec,map_smul,map_smul,smul_eq_mul,
    smul_eq_mul,norm_mul,norm_mul,nc,nb,norm_eq_re (P.trace_positive.positive_projection hq nq).le]
  ring

theorem saturated_closed : P.FusionSupport (P.saturatedAtoms q) := by
  refine ⟨?_,?_,?_⟩
  · change ‖F q P.unit‖ = _
    rw [← P.trace_inverse,norm_eq_re (P.trace_positive.positive_projection hq nq).le]
  · intro i hi
    change ‖F q (P.dual i)‖ = _
    have a := P.inverse_star q i
    rw [show star q = _ from hq.isSelfAdjoint] at a
    rw [← norm_star,← a]
    exact hi
  intro i j k hi hj hk
  have le (l : I) (_ : l ∈ univ) :
      P.fusionBasis.coeff i j l * ‖t (q*P.atom l)‖ ≤
        P.fusionBasis.coeff i j l * ((t q).re * d l) :=
    mul_le_mul_of_nonneg_left (trace_atom_le hq _ _) (P.fusionBasis.coeff_nonneg _ _ _)
  have e : ∑ l, P.fusionBasis.coeff i j l * ‖t (q*P.atom l)‖ =
      ∑ l, P.fusionBasis.coeff i j l * ((t q).re * d l) := by
    apply le_antisymm (sum_le_sum le)
    have r := h.saturated_mul hq nq hi hj
    rw [P.atom_mul,mul_sum,map_sum,P.fusionBasis.dimension_mul,mul_sum] at r
    calc
      _ = ‖∑ l, t (q * ((P.fusionBasis.coeff i j l : ℂ) • P.atom l))‖ := by
        rw [r]
        exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
      _ ≤ _ := (norm_sum_le _ _).trans_eq (sum_congr rfl fun l _ => by
        rw [mul_smul_comm,map_smul,smul_eq_mul,norm_mul,
          Complex.norm_of_nonneg (P.fusionBasis.coeff_nonneg _ _ _)])
  have a := mul_left_cancel₀ ((P.kernel_pos_iff i j k).mp hk).ne'
    ((sum_eq_sum_iff_of_le le).mp e k (mem_univ k))
  have s := h.saturated_standard hq nq
  have v : d k = w k := h.standardAtoms_closed.product (s hi) (s hj) hk
  rw [trace_atom_norm hq,v] at a
  exact mul_right_cancel₀ (P.weight_pos _).ne' a

theorem saturated_biprojection : P.Biprojection (indicator (P.saturatedAtoms q)) := by
  have a := h.saturated_closed hq nq
  have b : P.standard.FusionSupport (P.saturatedAtoms q) :=
    ⟨a.unit,a.dual,fun i j k hi hj hk => a.product hi hj ((P.standard_kernel i j k).mp hk)⟩
  exact standard_biprojection ((support_indicator _).le.trans (h.saturated_standard hq nq))
    (b.biprojection P.standard_multiplicative)

end DualSchur
end FusionBialgebra
end CatLib
