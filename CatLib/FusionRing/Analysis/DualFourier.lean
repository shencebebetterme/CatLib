/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 18:57:27 +08:00
-/
module

public import CatLib.FusionRing.Analysis.DensityTest
public import CatLib.FusionRing.Analysis.AtomBasis

/-! # Dual Fourier transform and modular conjugation

Liu, Palcoux and Wu, Definitions 2.31–2.33 and 3.1, Propositions
2.34 and 2.38. The dual transform includes both adjoints. Its
convolution coincides with the pointwise product transported by the
inverse Fourier transform. The contragredient rules need no self-duality.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionBialgebra
open scoped Classical ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {I A : Type*} [Fintype I] [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
  (P : FusionBialgebra I A)

def dualFourier : A ≃ₗ[ℂ] (I → ℂ) where
  toFun x := star (P.fourier.symm (star x))
  invFun f := star (P.fourier (star f))
  map_add' x y := by simp
  map_smul' c x := by simp [star_smul]
  left_inv x := by simp
  right_inv f := by simp

theorem dualFourier_apply (x : A) (i : I) :
    P.dualFourier x i = P.fourier.symm x (P.dual i) := by
  change star (P.fourier.symm (star x) i) = _
  rw [P.inverse_star,star_star]

theorem dualFourier_fourier (f : I → ℂ) (i : I) :
    P.dualFourier (P.fourier f) i = f (P.dual i) := by
  rw [P.dualFourier_apply,LinearEquiv.symm_apply_apply]

theorem dualFourier_plancherel (x y : A) :
    P.integral (star (P.dualFourier x) * P.dualFourier y) = P.trace (star x * y) := by
  change P.integral (star (star (P.fourier.symm (star x))) *
    star (P.fourier.symm (star y))) = _
  rw [star_star,mul_comm,← P.plancherel,LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply,star_star,P.trace_positive.1]

theorem dualFourier_convolution (x y : A) :
    P.dualFourier (P.dualConvolution x y) = P.dualFourier x * P.dualFourier y := by
  funext i
  rw [P.dualFourier_apply,dualConvolution,LinearEquiv.symm_apply_apply,
    Pi.mul_apply,Pi.mul_apply,P.dualFourier_apply,P.dualFourier_apply]

theorem dualConvolution_eq (x y : A) :
    P.dualConvolution x y = P.dualFourier.symm (P.dualFourier x * P.dualFourier y) := by
  rw [← P.dualFourier_convolution,LinearEquiv.symm_apply_apply]

theorem conjugate_eq (x : A) :
    P.conjugate x = P.dualFourier.symm (star (P.dualFourier x)) := by
  apply P.dualFourier.injective
  funext i
  rw [LinearEquiv.apply_symm_apply,P.dualFourier_apply,Pi.star_apply,P.dualFourier_apply,
    conjugate,LinearEquiv.symm_apply_apply,Pi.star_apply]

theorem conjugate_mul (x y : A) :
    P.conjugate (x * y) = P.conjugate x * P.conjugate y := by
  rw [conjugate,P.star_transform,LinearEquiv.apply_symm_apply]
  rfl

theorem conjugate_star (x : A) : P.conjugate (star x) = star (P.conjugate x) :=
  P.fourier_conjugate_star x

theorem conjugate_smul (c : ℂ) (x : A) : P.conjugate (c • x) = star c • P.conjugate x := by
  rw [conjugate,map_smul,star_smul,map_smul]
  rfl

theorem conjugate_add (x y : A) : P.conjugate (x + y) = P.conjugate x + P.conjugate y := by
  simp only [conjugate,map_add,star_add]

theorem conjugate_atom (i : I) : P.conjugate (P.atom i) = P.atom i := by
  rw [conjugate,P.inverse_atom,star_smul,star_inv₀,Complex.star_def,Complex.conj_ofReal,
    point_star,map_smul]
  rfl

def contragredient : A ≃ₗ[ℂ] A := P.dualFourier.trans P.fourier

theorem contragredient_apply (x : A) : P.contragredient x = P.conjugate (star x) := rfl

theorem contragredient_involutive : Function.Involutive P.contragredient := by
  intro x
  rw [P.contragredient_apply,P.contragredient_apply,← P.conjugate_star,
    star_star,P.conjugate_conjugate]

theorem contragredient_mul (x y : A) :
    P.contragredient (x*y) = P.contragredient y * P.contragredient x := by
  rw [P.contragredient_apply,star_mul,P.conjugate_mul]
  rfl

theorem contragredient_star (x : A) :
    P.contragredient (star x) = star (P.contragredient x) :=
  P.conjugate_star (star x)

theorem contragredient_atom (i : I) : P.contragredient (P.atom i) = P.atom (P.dual i) := by
  rw [P.contragredient_apply,P.atom_star,P.conjugate_atom]

theorem contragredient_sum (f : I → ℂ) :
    P.contragredient (∑ i, f i • P.atom i) = ∑ i, f i • P.atom (P.dual i) := by
  simp only [map_sum,map_smul,P.contragredient_atom]

end CatLib.FusionBialgebra
