/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 18:59:36 +08:00
-/
module

public import CatLib.FusionRing.Analysis.FourierReciprocity

/-! # Self-dual fusion bialgebras

Definitions 2.36–2.37 and Proposition 3.4 of Liu, Palcoux and Wu.
We keep both isomorphisms, use the actual traces, and do not assume
dual Schur positivity as data. This works at any gauge.
-/

@[expose] public section
noncomputable section
namespace CatLib.FourierPair
open scoped ComplexOrder Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable {I A : Type*} [Fintype I] [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
  (P : FourierPair I A)

def dualFourier : A ≃ₗ[ℂ] (I → ℂ) where
  toFun x := star (P.fourier.symm (star x))
  invFun f := star (P.fourier (star f))
  map_add' x y := by simp
  map_smul' c x := by simp [star_smul]
  left_inv x := by simp
  right_inv f := by simp

theorem dualFourier_convolution (x y : A) :
    P.dualFourier (P.dualConvolution x y) = P.dualFourier x * P.dualFourier y := by
  change star (P.fourier.symm (star _)) =
    star (P.fourier.symm (star x)) * star (P.fourier.symm (star y))
  rw [P.dualConvolution_star,dualConvolution,LinearEquiv.symm_apply_apply,star_mul']

/-- An isomorphism to the Fourier dual. -/
structure SelfDual where
  fromFunctions : (I → ℂ) ≃⋆ₐ[ℂ] A
  toFunctions : A ≃⋆ₐ[ℂ] (I → ℂ)
  interchange : ∀ f, toFunctions (P.fourier f) = P.dualFourier (fromFunctions f)
  trace_from : ∀ f, P.trace (fromFunctions f) = P.integral f
  trace_to : ∀ x, P.integral (toFunctions x) = P.trace x

variable {P} (D : P.SelfDual)
namespace SelfDual

def Symmetric : Prop := ∀ f, D.toFunctions (D.fromFunctions f) = f

theorem symmetric_iff : D.Symmetric ↔ ∀ x, D.fromFunctions (D.toFunctions x) = x := by
  constructor
  · intro h x
    exact D.toFunctions.injective (h _)
  · intro h f
    exact D.fromFunctions.injective (h _)

include D in
theorem mass_eq : P.integral 1 = P.trace 1 := by
  rw [← D.trace_from,map_one]

theorem convolution_eq (f g : I → ℂ) :
    D.fromFunctions (P.convolution f g) =
      P.dualConvolution (D.fromFunctions f) (D.fromFunctions g) := by
  apply P.dualFourier.injective
  rw [P.dualFourier_convolution,← D.interchange,← D.interchange,← D.interchange,
    P.fourier_convolution,map_mul]

include D in
theorem dual_schur (x y : A) : ∃ z, P.dualConvolution (star x * x) (star y * y) = star z * z := by
  obtain ⟨f,rfl⟩ := (show Function.Surjective D.fromFunctions from D.fromFunctions.surjective) x
  obtain ⟨g,rfl⟩ := (show Function.Surjective D.fromFunctions from D.fromFunctions.surjective) y
  rw [← map_star,← map_star,← map_mul,← map_mul,← D.convolution_eq]
  let h := P.convolution (star f * f) (star g * g)
  have pos : 0 ≤ h := P.schur _ _ (fun i => star_mul_self_nonneg (f i))
    (fun i => star_mul_self_nonneg (g i))
  refine ⟨D.fromFunctions (fun i => (Real.sqrt (h i).re : ℂ)),?_⟩
  rw [← map_star,← map_mul]
  apply congrArg D.fromFunctions
  funext i
  obtain ⟨hr,hi⟩ := Complex.nonneg_iff.mp (pos i)
  change h i = star (Real.sqrt (h i).re : ℂ) * _
  rw [Complex.star_def,Complex.conj_ofReal,← Complex.ofReal_mul,← pow_two,Real.sq_sqrt hr]
  exact Complex.ext rfl hi.symm

/-- The transform on the fusion algebra used to define the S-matrix. -/
def transform : A ≃ₗ[ℂ] A := D.toFunctions.toAlgEquiv.toLinearEquiv.trans P.fourier

theorem transform_apply (x : A) : D.transform x = P.fourier (D.toFunctions x) := rfl

theorem unitary (x y : A) :
    P.trace (star (D.transform x) * D.transform y) = P.trace (star x * y) := by
  rw [D.transform_apply,D.transform_apply,P.plancherel,← map_star,← map_mul,D.trace_to]

theorem square_iff :
    D.Symmetric ↔ ∀ x, D.transform (D.transform x) = P.fourier (P.dualFourier x) := by
  rw [D.symmetric_iff]
  simp only [D.transform_apply,D.interchange,EmbeddingLike.apply_eq_iff_eq]

theorem interchange_symm (h : D.Symmetric) (x : A) :
    D.transform x = D.fromFunctions (P.dualFourier x) := by
  apply (show Function.Injective D.toFunctions from D.toFunctions.injective)
  rw [D.transform_apply,D.interchange,D.symmetric_iff.mp h,h _]

end SelfDual
end CatLib.FourierPair
