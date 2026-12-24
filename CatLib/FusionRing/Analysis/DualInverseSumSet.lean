/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 20:52:50 +08:00
-/
module

public import CatLib.FusionRing.Analysis.SaturatedAtoms
public import Mathlib.Tactic.TFAE

/-! # Exact inverse sum-set theorem on the dual

Liu–Palcoux–Wu, Remark 6.18. Under dual Schur positivity all three
conditions of Theorem 6.17 are equivalent on the dual, even when the
dual algebra is noncommutative. The inclusion of projections is
written as an absorption equation.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionBialgebra
open scoped Classical ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
variable {I A : Type*} [Fintype I] [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    {P : FusionBialgebra I A} {p q d : A} {b : I → ℂ}
local notation "t" => P.trace
local notation "F" => P.fourier.symm
local notation "D" => P.dualConvolution
local notation "R" => P.trace_positive.rangeProj
local notation "S" => P.trace_positive.size
local notation "B" => P.dualProj b

namespace Biprojection
variable (hb : P.Biprojection b)
include hb

theorem inverse_dual_support : Function.support (F B) = Function.support b := by
  rw [dualProj,map_smul,LinearEquiv.symm_apply_apply,support_smul
    (inv_ne_zero (P.size_ne hb.nonzero))]

theorem conjugate_dual : P.conjugate B = B := by
  rw [dualProj,P.conjugate_smul,star_inv₀,Complex.star_def,Complex.conj_ofReal,conjugate,
    LinearEquiv.symm_apply_apply,show star b = b from hb.projection.isSelfAdjoint]

theorem dual_product_support (x : A) :
    Function.support (F (D x B)) ⊆ Function.support b := by
  rw [dualConvolution,LinearEquiv.symm_apply_apply,← hb.inverse_dual_support]
  intro i n
  exact right_ne_zero_of_mul (show F x i * F B i ≠ 0 from n)

theorem translation_support (q : A) :
    Function.support (F (P.dualTranslate B q)) ⊆ Function.support b := by
  rw [dualTranslate,P.dualConvolution_comm,map_smul]
  intro i n
  refine hb.dual_product_support q ?_
  intro e
  exact n (by rw [Pi.smul_apply,e,smul_zero])

variable [FiniteDimensional ℂ A]

theorem dual_range_support (x : A) :
    Function.support (F (R (D x B))) ⊆ Function.support b :=
  P.trace_positive.range_mem hb.support.algebra (hb.dual_product_support x)

end Biprojection

variable [FiniteDimensional ℂ A]
namespace DualSchur
variable (h : P.DualSchur)
include h

theorem saturated_anti (hq : IsStarProjection q) (hd : IsStarProjection d) (e : d*q = q) :
    P.saturatedAtoms d ⊆ P.saturatedAtoms q := by
  intro i hi
  have a := h.projection_bound (hq.sub_of_mul_eq_right hd e) i
  rw [map_sub,Pi.sub_apply,map_sub,Complex.sub_re] at a
  have c : ‖F d i‖ = (t d).re := hi
  exact le_antisymm (h.projection_bound hq i) (by linarith [norm_sub_norm_le (F d i) (F q i)])

theorem shift_saturated (hd : P.DualShift b d) : Function.support b ⊆ P.saturatedAtoms d := by
  have e : P.dualTranslate B d = d := by
    rw [dualTranslate,P.dualConvolution_comm,hd.fixed,hd.mass,
      inv_smul_smul₀ (P.trace_positive.positive_projection hd.projection hd.nonzero).ne']
  rw [← hd.base.inverse_dual_support,← h.translate_projection_iff hd.base.dual_projection
    hd.projection hd.nonzero,e]
  exact hd.projection

theorem translate_shift (hb : P.Biprojection b) (hq : IsStarProjection q) (nq : q ≠ 0)
    (e : Function.support b ⊆ P.saturatedAtoms q) :
    P.DualShift b (P.dualTranslate B q) ∧ P.dualTranslate B q * q = q := by
  let z := P.dualTranslate B q
  have hz : IsStarProjection z :=
    (h.translate_projection_iff hb.dual_projection hq nq).mpr (hb.inverse_dual_support.le.trans e)
  have s : P.DualShift b z := ⟨hb,hz,(P.dualTranslate_trace hq nq _).symm,
    (dual_fixed_iff hb).mpr (hb.translation_support q)⟩
  refine ⟨s,?_⟩
  have v : D B q = t q • z :=
    (smul_inv_smul₀ (P.trace_positive.positive_projection hq nq).ne' _).symm
  have a := h.pairing (.projection hb.dual_projection) (.projection hq) z
  rw [v,smul_mul_assoc,hz.isIdempotentElem.eq,map_smul,smul_eq_mul,← s.mass,
    hb.conjugate_dual,P.dualConvolution_comm _ z,s.fixed,smul_mul_assoc,map_smul,smul_eq_mul,
    mul_comm (t q)] at a
  have k := mul_left_cancel₀
    (P.trace_positive.positive_projection hb.dual_projection hb.dual_nonzero).ne' a
  have u := (P.trace_positive.orthogonal_iff (.projection hz.one_sub) (.projection hq)).mp
    (by rw [sub_mul,one_mul,map_sub,k,sub_self])
  rw [sub_mul,one_mul,sub_eq_zero] at u
  exact u.symm

theorem sum_set_eq_iff_shift (hp : IsStarProjection p) (hq : IsStarProjection q)
    (np : p ≠ 0) (nq : q ≠ 0) :
    S (D p q) = S p ↔ ∃ b d, P.DualShift b d ∧ d*q = q ∧
      ∃ x ≠ 0, p = R (D x (P.dualProj b)) := by
  rw [h.sum_set_eq_iff hp hq nq,h.translate_projection_iff hp hq nq]
  constructor
  · intro e
    have hb := h.saturated_biprojection hq nq
    obtain ⟨s,r⟩ := h.translate_shift hb hq nq (support_indicator _).le
    refine ⟨_,_,s,r,p,np,?_⟩
    rw [(dual_fixed_iff hb).mpr (e.trans (support_indicator _).ge),
      P.trace_positive.range_smul (P.trace_positive.positive_projection hb.dual_projection
        hb.dual_nonzero).ne',P.trace_positive.range_eq hp]
  rintro ⟨b,d,s,r,x,_,hx⟩
  rw [hx]
  exact (s.base.dual_range_support x).trans
    ((h.shift_saturated s).trans (h.saturated_anti hq s.projection r))

theorem inverse_sum_set (hp : IsStarProjection p) (hq : IsStarProjection q)
    (np : p ≠ 0) (nq : q ≠ 0) :
    List.TFAE [S (D p q) = S p, IsStarProjection ((S q : ℂ)⁻¹ • D p q),
      ∃ b d, P.DualShift b d ∧ d*q = q ∧ ∃ x ≠ 0, p = R (D x (P.dualProj b))] := by
  tfae_have 1 ↔ 2 := by
    rw [P.trace_positive.size_cast,P.trace_positive.range_eq hq]
    exact h.sum_set_eq_iff hp hq nq
  tfae_have 1 ↔ 3 := h.sum_set_eq_iff_shift hp hq np nq
  tfae_finish

end DualSchur
end CatLib.FusionBialgebra
