/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 20:07:45 +08:00
-/
module

public import CatLib.FusionRing.Analysis.SumSet

/-! # Algebra and order of the convolution product

The anti-linear involution is the pullback of star on the Fourier side.
We record separately the identities that need multiplicative weights.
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

def adjoint (f : I → ℂ) := P.fourier.symm (star (P.fourier f))

theorem adjoint_apply (x : I → ℂ) (i : I) : P.adjoint x i = star (x (P.dual i)) :=
  P.conjugation x i

theorem adjoint_adjoint (x : I → ℂ) : P.adjoint (P.adjoint x) = x := by
  simp [adjoint]

theorem adjoint_point (i : I) : P.adjoint (point i) = point (P.dual i) := by
  rw [adjoint,P.star_fourier_point,LinearEquiv.symm_apply_apply]

theorem adjoint_smul (r : ℂ) (x : I → ℂ) : P.adjoint (r • x) = star r • P.adjoint x := by
  rw [adjoint,adjoint,map_smul,star_smul,map_smul]

theorem fourier_adjoint (x : I → ℂ) : P.fourier (P.adjoint x) = star (P.fourier x) :=
  P.fourier.apply_symm_apply _

theorem fourier_convolution (x y : I → ℂ) :
    P.fourier (P.convolution x y) = P.fourier x * P.fourier y := P.fourier.apply_symm_apply _

theorem adjoint_convolution (x y : I → ℂ) :
    P.adjoint (P.convolution x y) = P.convolution (P.adjoint y) (P.adjoint x) := by
  apply P.fourier.injective
  simp only [P.fourier_adjoint,P.fourier_convolution,star_mul]

theorem adjoint_projection {p : I → ℂ} (hp : IsStarProjection p) :
    IsStarProjection (P.adjoint p) := by
  have e : P.adjoint p = p ∘ P.dual := by
    ext1 i
    rw [P.adjoint_apply]
    exact congrFun (show star p = p from hp.isSelfAdjoint) _
  rw [e]
  constructor
  · exact funext fun i => congrFun (show p * p = p from hp.isIdempotentElem) (P.dual i)
  · exact funext fun i => congrFun (show star p = p from hp.isSelfAdjoint) (P.dual i)

theorem size_adjoint (p : I → ℂ) : P.size (P.adjoint p) = P.size p := by
  rw [size,size,P.lpNorm_one,P.lpNorm_one]
  conv_rhs => rw [← Equiv.sum_comp P.dual]
  exact sum_congr rfl fun i _ => by simp [supportProj,indicator,P.adjoint_apply,P.measure_dual]

theorem convolution_assoc (f g h : I → ℂ) :
    P.convolution (P.convolution f g) h = P.convolution f (P.convolution g h) := by
  simp only [convolution,LinearEquiv.apply_symm_apply,mul_assoc]

theorem smul_convolution (c : ℂ) (x y : I → ℂ) :
    P.convolution (c • x) y = c • P.convolution x y := by
  rw [convolution,convolution,map_smul,smul_mul_assoc,map_smul]

theorem convolution_smul (c : ℂ) (x y : I → ℂ) :
    P.convolution x (c • y) = c • P.convolution x y := by
  rw [convolution,convolution,map_smul,mul_smul_comm,map_smul]

theorem convolution_mono {f g x y : I → ℂ} (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hx : f ≤ x) (hy : g ≤ y) : P.convolution f g ≤ P.convolution x y := by
  have l := P.convolution_nonneg (sub_nonneg.mpr hx) hg
  have r := P.convolution_nonneg (hf.trans hx) (sub_nonneg.mpr hy)
  rw [convolution,map_sub,sub_mul,map_sub] at l
  rw [convolution,map_sub,mul_sub,map_sub] at r
  exact (sub_nonneg.mp l).trans (sub_nonneg.mp r)

theorem unit_convolution (x : I → ℂ) : P.convolution (point P.unit) x = x := by
  rw [convolution,P.point_unit,LinearEquiv.apply_symm_apply,one_mul,LinearEquiv.symm_apply_apply]

theorem convolution_unit (x : I → ℂ) : P.convolution x (point P.unit) = x := by
  rw [convolution,P.point_unit,LinearEquiv.apply_symm_apply,mul_one,LinearEquiv.symm_apply_apply]

theorem trace_fourier (x : I → ℂ) : P.trace (P.fourier x) = x P.unit := by
  rw [P.trace_eq_coord,P.atomBasis_coord,LinearEquiv.symm_apply_apply,
    P.weight_unit,Complex.ofReal_one,mul_one]

theorem projection_integral {p : I → ℂ} (hp : IsStarProjection p) :
    (P.size p : ℂ) = P.integral p := by
  rw [P.size_integral,supportProj_eq hp]

theorem fourier_projection_square {p : I → ℂ} (hp : IsStarProjection p) :
    P.trace (star (P.fourier p) * P.fourier p) = (P.size p : ℂ) := by
  rw [P.plancherel,show star p = p from hp.isSelfAdjoint,
    show p * p = p from hp.isIdempotentElem,P.projection_integral hp]

theorem convolution_at_unit (x y : I → ℂ) :
    P.convolution (P.adjoint x) y P.unit = P.integral (star x * y) := by
  rw [← P.trace_fourier (P.convolution _ _),P.fourier_convolution,P.fourier_adjoint,P.plancherel]

theorem adjoint_convolution_self {p : I → ℂ} (hp : IsStarProjection p) :
    P.convolution (P.adjoint p) p P.unit = (P.size p : ℂ) := by
  rw [← P.trace_fourier (P.convolution _ _),P.fourier_convolution,P.fourier_adjoint,P.fourier_projection_square hp]

theorem convolution_one (m : P.weights.Multiplicative) (x : I → ℂ) :
    P.convolution x 1 = P.integral x • (1 : I → ℂ) := by
  apply P.fourier.injective
  rw [P.fourier_convolution,map_smul]
  simpa only [P.weights_fourier,P.weights_integral,LinearEquiv.symm_apply_apply] using
    m.sum_linear (P.fourier x)

theorem one_convolution (m : P.weights.Multiplicative) (x : I → ℂ) :
    P.convolution 1 x = P.integral x • (1 : I → ℂ) := by
  have h := (m.sum_central (P.fourier x)).eq
  rw [P.weights_fourier] at h
  rw [← P.convolution_one m,convolution,convolution,h]

theorem integral_convolution (m : P.weights.Multiplicative) (x y : I → ℂ) :
    P.integral (P.convolution x y) = P.integral x * P.integral y := by
  have e := P.convolution_assoc x y 1
  rw [P.convolution_one m,P.convolution_one m,P.convolution_smul,P.convolution_one m,
    smul_smul,mul_comm] at e
  simpa using congrFun e P.unit

end CatLib.FusionBialgebra
