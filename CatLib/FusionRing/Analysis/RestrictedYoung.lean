/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 23:18:30 +08:00
-/
module

public import CatLib.FusionRing.Analysis.SmallAtoms

/-! # The optimal uniform constant in restricted dual Young
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionBialgebra
open Real Finset WeightedLp
open scoped Classical ComplexOrder
attribute [local irreducible] IsPositiveTrace.schatten IsPositiveTrace.size IsPositiveTrace.entropy
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
variable {I A : Type*} [Fintype I] [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    (P : FusionBialgebra I A)

variable [FiniteDimensional ℂ A] {a b r : ℝ}
local notation "K" => P.endpoint
local notation "s" => P.trace_positive.schatten

/-- Proposition 5.12 with the optimal uniform constant for
Definition 2.13. The three powers from Hausdorff–Young add to one. -/
theorem weighted_restricted (ha : a ∈ Set.Icc (1/2 : ℝ) 1) (hb : b ∈ Set.Icc (1/2 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) (1/2)) (e : a+b = 1+r) (x y : A) :
    s r (P.dualConvolution x y) ≤ K * (s a x * s b y) := by
  have h := P.endpoint_bound
  have hi := h.inverse P.endpoint_pos.le
  have g := h.hausdorff_young P.endpoint_pos.le (a := 1-r)
    (by constructor <;> linarith [hr.1,hr.2]) (P.fourier.symm x * P.fourier.symm y)
  rw [sub_sub_cancel] at g
  have f := P.integral_positive.product_holder (sub_nonneg.mpr ha.2) (sub_nonneg.mpr hb.2)
    (sub_le_self 1 hr.1) (by linarith) (P.fourier.symm x) (P.fourier.symm y)
  have d := mul_le_mul (hi.hausdorff_young P.endpoint_pos.le ha x)
    (hi.hausdorff_young P.endpoint_pos.le hb y) (P.integral_positive.schatten_nonneg _ _)
    (mul_nonneg (Real.rpow_nonneg P.endpoint_pos.le _) (P.trace_positive.schatten_nonneg _ _))
  refine (g.trans (mul_le_mul_of_nonneg_left (f.trans d)
    (Real.rpow_nonneg P.endpoint_pos.le _))).trans_eq ?_
  rw [mul_mul_mul_comm (K ^ (2*a-1)),← mul_assoc,← Real.rpow_add P.endpoint_pos,
    ← Real.rpow_add P.endpoint_pos,show 2*(1-r)-1+(2*a-1+(2*b-1)) = 1 by linarith,
    Real.rpow_one]

omit [FiniteDimensional ℂ A] in
theorem dualConvolution_atom (i : I) :
    P.dualConvolution (P.atom i) (P.atom i) = (P.weight i : ℂ)⁻¹ • P.atom i := by
  apply P.fourier.symm.injective
  rw [dualConvolution,LinearEquiv.symm_apply_apply,map_smul,P.inverse_atom,
    smul_mul_assoc,mul_smul_comm,(point_projection i).isIdempotentElem.eq]

/-- The single endpoint with exponents `2,2,∞` already detects the
optimal constant for the whole range. -/
theorem restricted_iff (c : ℝ) :
    (∀ x y, s 0 (P.dualConvolution x y) ≤ c * (s (1/2) x * s (1/2) y)) ↔ K ≤ c := by
  constructor
  · intro h
    apply (P.endpoint_le_iff _).mpr
    intro i
    have u := h (P.atom i) (P.atom i)
    rw [P.dualConvolution_atom,P.trace_positive.schatten_smul (by simp),norm_inv,
      Complex.norm_of_nonneg (P.weight_pos _).le,P.atom_op,P.atom_two,one_mul,mul_one,
      inv_mul_le_iff₀ (P.weight_pos _),mul_comm (P.weight i)] at u
    exact u
  · intro h x y
    exact (P.weighted_restricted (by norm_num) (by norm_num) (by norm_num) (by norm_num) x y).trans
      (mul_le_mul_of_nonneg_right h (mul_nonneg (P.trace_positive.schatten_nonneg _ _)
        (P.trace_positive.schatten_nonneg _ _)))

namespace TwoPoint

theorem restricted_fails :
    ¬ ∀ x y, tiny.bialgebra.trace_positive.schatten 0 (tiny.bialgebra.dualConvolution x y) ≤
      tiny.bialgebra.trace_positive.schatten (1/2) x * tiny.bialgebra.trace_positive.schatten (1/2) y := by
  simpa only [one_mul] using (show ¬ ∀ x y,
    tiny.bialgebra.trace_positive.schatten 0 (tiny.bialgebra.dualConvolution x y) ≤ 1 *
      (tiny.bialgebra.trace_positive.schatten (1/2) x * tiny.bialgebra.trace_positive.schatten (1/2) y)
    from by rw [tiny.bialgebra.restricted_iff,tiny_endpoint]; norm_num)

end TwoPoint

end CatLib.FusionBialgebra
