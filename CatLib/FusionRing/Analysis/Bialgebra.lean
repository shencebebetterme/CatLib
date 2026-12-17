/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-11 03:11:42 +08:00
-/
module

public import CatLib.FusionRing.ComplexBasedRing
public import Mathlib.Analysis.Complex.Order

/-! # Finite fusion bialgebras in function coordinates

We write the commutative side as functions on a finite set with pointwise
operations. Minimal projections are point masses. On the other side a
faithful positive trace gives the inner product `⟪x,y⟫ = τ(x* y)`.
We use algebraic positivity `x = z* z` and need no choice of operator norm.

See Liu, Palcoux and Wu, *Fusion bialgebras and Fourier analysis*,
Definitions 2.11 and 2.13 and §8.
-/

@[expose] public section
noncomputable section
namespace CatLib
open scoped ComplexOrder Classical

/-- A canonically normalized fusion bialgebra on `ℂᴵ` and a tracial
star algebra. The permutation describes modular conjugation on the
minimal projections, and `F⁻¹(1) = δₑ` has trace one. -/
structure FusionBialgebra (I A : Type*) [Fintype I] [Ring A] [Algebra ℂ A]
    [StarRing A] [StarModule ℂ A] where
  /-- The Fourier transform from functions to the fusion algebra. -/
  fourier : (I → ℂ) ≃ₗ[ℂ] A
  /-- Integration against the weights of the minimal projections. -/
  integral : (I → ℂ) →ₗ[ℂ] ℂ
  /-- The fusion algebra trace `τ`. -/
  trace : A →ₗ[ℂ] ℂ
  integral_positive : IsPositiveTrace integral
  trace_positive : IsPositiveTrace trace
  plancherel : ∀ f g, trace (star (fourier f) * fourier g) = integral (star f * g)
  schur : ∀ f g, 0 ≤ f → 0 ≤ g → 0 ≤ fourier.symm (fourier f * fourier g)
  /-- The involution `i ↦ i*` on the atoms. -/
  dual : Equiv.Perm I
  dual_involutive : Function.Involutive dual
  conjugation : ∀ f i, fourier.symm (star (fourier f)) i = star (f (dual i))
  /-- The distinguished atom. -/
  unit : I
  jones : ∀ i, fourier.symm 1 i = if i = unit then 1 else 0
  normalized : integral (fourier.symm 1) = 1

namespace FusionBialgebra
variable {I A : Type*} [Fintype I] [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
  (P : FusionBialgebra I A)

/-- Convolution of functions, `f ∗ g = F⁻¹(F(f)F(g))`. -/
def convolution (f g : I → ℂ) : I → ℂ := P.fourier.symm (P.fourier f * P.fourier g)

/-- Convolution on the dual, `x ⋆ y = F(F⁻¹(x) F⁻¹(y))`. -/
def dualConvolution (x y : A) : A := P.fourier (P.fourier.symm x * P.fourier.symm y)

theorem dualConvolution_comm (x y : A) : P.dualConvolution x y = P.dualConvolution y x := by
  rw [dualConvolution,dualConvolution,mul_comm]

theorem dualConvolution_assoc (x y z : A) :
    P.dualConvolution (P.dualConvolution x y) z = P.dualConvolution x (P.dualConvolution y z) := by
  simp only [dualConvolution,LinearEquiv.symm_apply_apply,mul_assoc]

/-- Dual Schur positivity requires that `x* x ⋆ y* y` be a positive operator
for every pair `x,y`. This is an extra property of a fusion bialgebra. -/
def DualSchur : Prop :=
  ∀ x y : A, ∃ z : A, P.dualConvolution (star x * x) (star y * y) = star z * z

end FusionBialgebra
end CatLib
