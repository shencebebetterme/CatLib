/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-22 21:04:57 +08:00
-/
module

public import CatLib.FusionCategory.SmallGlobal.CubicSigns

/-! # Orienting the triples and recovering the S-matrix -/

@[expose] public section
noncomputable section
namespace CatLib.SmallGlobal.Cubic
open CategoryTheory MonoidalCategory FusionCenter
open scoped Classical ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {C : Type 1} [Category.{0} C] [BraidedFusionCategory ℂ C] [Fintype (SimpleClass C)]
local notation "L" => SimpleClass C
local notation "u" => fusionUnitClass (C := C) ℂ
variable {r : RibbonStructure C}
local notation "S" => r.sMatrix ℂ
local notation "d" => ribbonSimpleDimension r
local notation "f" => (fun i : SimpleClass C => fusionFPDim ℂ (SimpleClass.rep i))
local notation "F" => (fusionGlobalFPDim (C := C) ℂ:ℂ)

namespace Frame
variable (H : Frame r)
local notation "x" => d H.b
local notation "τ" => H.σ

theorem cubic : x ^ 3 - 3 * x + 1 = 0 := by
  have sm := H.q_sum
  rw [Fin.sum_univ_three] at sm
  change H.q 0 ^ 3 - 3 * H.q 0 + 1 = 0
  have prod : H.q 0 * H.q 1 * H.q 2 = -1 := H.negative
  linear_combination (H.q 0)^2 * sm - H.q 0 * H.q_pair + prod

theorem follows : ∃ k : Fin 3, (k = 1 ∨ k = 2) ∧ H.q k = x^2-2 := by
  have sm := H.q_sum
  rw [Fin.sum_univ_three] at sm
  have cubic : H.q 0 ^ 3 - 3 * H.q 0 + 1 = 0 := H.cubic
  have e : (H.q 1 - (H.q 0^2-2)) * (H.q 2 - (H.q 0^2-2)) = 0 := by
    linear_combination H.q_pair - (H.q 0^2 + H.q 0 - 2)*sm + (H.q 0 + 1)*cubic
  rcases mul_eq_zero.mp e with a|a
  · exact ⟨1,.inl rfl,sub_eq_zero.mp a⟩
  exact ⟨2,.inr rfl,sub_eq_zero.mp a⟩

theorem root_small : 0 < (d H.b).re ∧ (d H.b).re < 1 := by
  have e := H.fp H.b
  rw [H.bottom_one] at e
  have p := fusionFPDim_rep_pos ℂ H.b
  have ne := H.nontrivial 0
  have l := one_le_fusionFPDim_of_nonzero ℂ H.b.rep (fun z => id_nonzero _ (z.eq_of_src _ _))
  have a : (d H.b).re = (f H.b)⁻¹ := by
    apply Complex.ofReal_injective
    rw [show ((d H.b).re : ℂ) = d H.b from H.q_real 0,Complex.ofReal_inv]
    exact (eq_inv_of_mul_eq_one_right e.symm)
  rw [a]
  refine ⟨inv_pos.mpr p,inv_lt_one_of_one_lt₀ (lt_of_le_of_ne l ?_)⟩
  intro one
  rw [← one,Complex.ofReal_one,one_mul] at e
  apply ne
  change (d H.b)^2 = 1
  rw [← e,one_pow]

theorem signed_positive (i : Fin 3) : 0 < (H.phase u i * H.q i).re := by
  have e := H.fp (H.A i)
  rw [H.entry_A] at e
  change 0 < (H.phase u i * H.aut i (d H.b)).re
  rw [e,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  exact mul_pos (fusionFPDim_rep_pos ℂ _) H.root_small.1

variable {k : Fin 3} (nk : k = 1 ∨ k = 2) (hk : H.q k = ribbonSimpleDimension r H.b ^ 2 - 2)
include nk hk

theorem third : H.q (k+k) = 2 - x - x^2 := by
  have e : x + H.q k + H.q (k+k) = 0 := by
    have s := H.q_sum
    rw [Fin.sum_univ_three] at s
    rcases nk with rfl|rfl
    · exact s
    change H.q 0 + H.q 2 + H.q 1 = 0
    linear_combination s
  rw [hk] at e
  linear_combination e

omit nk in
theorem sign_next : H.phase u k = -1 := by
  refine (H.phase_sign u k).resolve_left fun e => ?_
  have gt := H.signed_positive k
  rw [e,one_mul,hk] at gt
  have h := H.root_small
  have re : (x ^ 2 - 2).re = (d H.b).re^2-2 := by
    have r' : ((d H.b).re : ℂ) = d H.b := H.q_real 0
    conv_lhs => rw [← r']
    norm_cast
  rw [re] at gt
  nlinarith [h.1,h.2]

theorem sign_last : H.phase u (k+k) = 1 := by
  refine (H.phase_sign u (k+k)).resolve_right fun e => ?_
  have gt := H.signed_positive (k+k)
  rw [e,neg_one_mul,H.third nk hk] at gt
  have h := H.root_small
  have re : (2 - x - x^2).re = 2 - (d H.b).re - (d H.b).re^2 := by
    have r' : ((d H.b).re : ℂ) = d H.b := H.q_real 0
    conv_lhs => rw [← r']
    norm_cast
  rw [Complex.neg_re,re] at gt
  nlinarith [h.1,h.2]

end Frame
end CatLib.SmallGlobal.Cubic
