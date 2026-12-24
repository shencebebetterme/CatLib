/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 20:08:33 +08:00
-/
module

public import CatLib.FusionRing.Analysis.Convolution

/-! # Biprojections and their normalization

Liu–Palcoux–Wu, Definition 6.2 and Proposition 6.3. For a nonzero
biprojection the scalar is uniquely determined. The argument uses
Plancherel and the atom over the unit, without any weight formula.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionBialgebra
open scoped ComplexOrder Classical
open Finset
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {I A : Type*} [Fintype I] [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    (P : FusionBialgebra I A)

/-- A nonzero projection whose Fourier transform is a scalar multiple of a projection. -/
structure Biprojection (b : I → ℂ) : Prop where
  projection : IsStarProjection b
  nonzero : b ≠ 0
  image : ∃ (c : ℂ) (q : A), IsStarProjection q ∧ P.fourier b = c • q

def dualProj (b : I → ℂ) : A := (P.size b : ℂ)⁻¹ • P.fourier b

theorem size_ne {b : I → ℂ} (n : b ≠ 0) : (P.size b : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (P.size_pos n).ne'

theorem biprojection_scalar {b : I → ℂ} (hb : IsStarProjection b) (nb : b ≠ 0)
    {q : A} (hq : IsStarProjection q) {c : ℂ} (e : P.fourier b = c • q) :
    b P.unit = 1 ∧ c = (P.size b : ℂ) := by
  have h : star (P.fourier b) * P.fourier b = star c • P.fourier b := by
    rw [e,star_smul,smul_mul_assoc,show star q = q from hq.isSelfAdjoint,
      mul_smul_comm,show q*q=q from hq.isIdempotentElem]
  have t := P.fourier_projection_square hb
  rw [h,map_smul,smul_eq_mul,P.trace_fourier] at t
  rcases projection_coord hb P.unit with z | o
  · rw [z,mul_zero] at t
    exact (P.size_ne nb t.symm).elim
  rw [o,mul_one] at t
  refine ⟨o,?_⟩
  apply star_injective
  rw [t,Complex.star_def,Complex.conj_ofReal]

variable {P} {b : I → ℂ}
namespace Biprojection
variable (h : P.Biprojection b)
include h

theorem unit : b P.unit = 1 := by
  obtain ⟨_,_,hq,e⟩ := h.image
  exact (P.biprojection_scalar h.projection h.nonzero hq e).1

theorem dual_projection : IsStarProjection (P.dualProj b) := by
  obtain ⟨c,q,hq,e⟩ := h.image
  have t := (P.biprojection_scalar h.projection h.nonzero hq e).2
  rwa [dualProj,e,t,inv_smul_smul₀ (P.size_ne h.nonzero)]

theorem fourier_eq : P.fourier b = (P.size b : ℂ) • P.dualProj b :=
  (smul_inv_smul₀ (P.size_ne h.nonzero) _).symm

theorem adjoint : P.adjoint b = b := by
  apply P.fourier.injective
  rw [P.fourier_adjoint,h.fourier_eq,star_smul,Complex.star_def,Complex.conj_ofReal,
    show star (P.dualProj b) = _ from h.dual_projection.isSelfAdjoint]

theorem convolution : P.convolution b b = (P.size b : ℂ) • b := by
  apply P.fourier.injective
  rw [P.fourier_convolution,map_smul,h.fourier_eq,smul_mul_assoc,mul_smul_comm,
    show P.dualProj b * P.dualProj b = _ from h.dual_projection.isIdempotentElem]

theorem trace_dual : P.trace (P.dualProj b) = (P.size b : ℂ)⁻¹ := by
  rw [dualProj,map_smul,smul_eq_mul,P.trace_fourier,h.unit,mul_one]

theorem uncertainty : (P.size b : ℂ) * P.trace (P.dualProj b) = 1 := by
  rw [h.trace_dual,mul_inv_cancel₀ (P.size_ne h.nonzero)]

theorem dual_convolution :
    P.dualConvolution (P.dualProj b) (P.dualProj b) = P.trace (P.dualProj b) • P.dualProj b := by
  rw [h.trace_dual,dualConvolution,dualProj,map_smul,LinearEquiv.symm_apply_apply,
    smul_mul_assoc,mul_smul_comm,show b*b=b from h.projection.isIdempotentElem,map_smul,map_smul]

end Biprojection

theorem biprojection_iff :
    P.Biprojection b ↔ IsStarProjection b ∧ b ≠ 0 ∧
      P.adjoint b = b ∧ P.convolution b b = (P.size b : ℂ) • b := by
  refine ⟨fun h => ⟨h.projection,h.nonzero,h.adjoint,h.convolution⟩,?_⟩
  rintro ⟨hb,n,e,t⟩
  refine ⟨hb,n,_,P.dualProj b,?_,(smul_inv_smul₀ (P.size_ne n) _).symm⟩
  constructor
  · change P.dualProj b * P.dualProj b = P.dualProj b
    rw [dualProj,smul_mul_assoc,mul_smul_comm,← P.fourier_convolution,t,
      map_smul,inv_smul_smul₀ (P.size_ne n)]
  · change star (P.dualProj b) = P.dualProj b
    rw [dualProj,star_smul,star_inv₀,Complex.star_def,Complex.conj_ofReal,← P.fourier_adjoint,e]

end CatLib.FusionBialgebra
