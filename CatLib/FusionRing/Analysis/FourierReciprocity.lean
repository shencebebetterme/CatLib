/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 18:58:07 +08:00
-/
module

public import CatLib.FusionRing.Analysis.DualFourier
public import CatLib.FusionRing.Analysis.NormalizedPair

/-! # Frobenius reciprocity on both sides of a Fourier pair

Liu, Palcoux and Wu, Propositions 2.21 and 3.2. The conjugation
on the entire right-hand side is essential for complex inputs.
Neither identity needs a normalization.
-/

@[expose] public section
noncomputable section
namespace CatLib
open scoped Classical ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {I A : Type*} [Fintype I] [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]

namespace FourierPair
variable (P : FourierPair I A)

def convolution (f g : I → ℂ) := P.fourier.symm (P.fourier f * P.fourier g)

def dualConvolution (x y : A) := P.fourier (P.fourier.symm x * P.fourier.symm y)

def conjugate (x : A) := P.fourier (star (P.fourier.symm x))

theorem canonical_convolution (f g : I → ℂ) :
    P.canonical.convolution f g = (P.scale : ℂ) • P.convolution f g := by
  change (P.scale : ℂ)⁻¹ • P.fourier.symm
    (((P.scale : ℂ) • P.fourier f) * ((P.scale : ℂ) • P.fourier g)) = _
  rw [smul_mul_assoc,mul_smul_comm,map_smul,map_smul,inv_smul_smul₀ P.scale_ne]
  rfl

theorem star_convolution (f g : I → ℂ) :
    star (P.convolution f g) = P.convolution (star f) (star g) := by
  have h := P.canonical.star_convolution f g
  rw [P.canonical_convolution,P.canonical_convolution,star_smul,
    Complex.star_def,Complex.conj_ofReal] at h
  exact smul_right_injective _ P.scale_ne h

theorem conj_star (f : I → ℂ) : P.conj (star f) = star (P.conj f) := by
  funext i
  rw [P.conjugation,Pi.star_apply,Pi.star_apply,P.conjugation]

theorem fourier_conj (f : I → ℂ) : P.fourier (P.conj f) = star (P.fourier f) :=
  P.fourier.apply_symm_apply _

theorem fourier_convolution (f g : I → ℂ) :
    P.fourier (P.convolution f g) = P.fourier f * P.fourier g :=
  P.fourier.apply_symm_apply _

theorem reciprocity (f g h : I → ℂ) :
    P.integral (P.convolution f g * h) =
      star (P.integral (P.convolution (P.conj h) (star f) * P.conj g)) := by
  rw [← P.integral_positive.2.1,star_mul,P.star_convolution,star_star,← P.conj_star h]
  conv_lhs => rw [mul_comm _ h,← star_star h]
  rw [← P.plancherel,← P.plancherel,P.fourier_convolution,
    P.fourier_convolution,P.fourier_conj,P.fourier_conj,star_star]
  rw [P.trace_positive.1 (P.fourier g),mul_assoc]

theorem dualConvolution_star (x y : A) :
    star (P.dualConvolution x y) = P.dualConvolution (star x) (star y) := by
  rw [dualConvolution,← P.fourier_conj,P.conj_mul]
  simp only [conj,LinearEquiv.apply_symm_apply,dualConvolution]

theorem dual_reciprocity (x y z : A) :
    P.trace (P.dualConvolution x y * z) =
      star (P.trace (P.dualConvolution (P.conjugate x) (star z) * star y)) := by
  have k : star (P.conjugate x) = P.conjugate (star x) := by
    rw [conjugate,← P.fourier_conj,P.conj_star]
    simp only [conj,LinearEquiv.apply_symm_apply,conjugate]
  rw [← P.trace_positive.2.1,star_mul,star_star,P.dualConvolution_star,star_star,k]
  have e (u v : A) : P.trace (u*v) =
      P.integral (star (P.fourier.symm (star u)) * P.fourier.symm v) := by
    rw [← P.plancherel,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,star_star]
  rw [e,e,P.dualConvolution_star]
  simp only [conjugate,dualConvolution,LinearEquiv.symm_apply_apply,star_mul,mul_assoc]

end FourierPair

namespace FusionBialgebra
variable (P : FusionBialgebra I A)

theorem reciprocity (f g h : I → ℂ) :
    P.integral (P.convolution f g * h) =
      star (P.integral (P.convolution (P.fourier.symm (star (P.fourier h))) (star f) *
        P.fourier.symm (star (P.fourier g)))) :=
  P.toFourierPair.reciprocity f g h

theorem dual_reciprocity (x y z : A) :
    P.trace (P.dualConvolution x y * z) =
      star (P.trace (P.dualConvolution (P.conjugate x) (star z) * star y)) :=
  P.toFourierPair.dual_reciprocity x y z

end FusionBialgebra
end CatLib
