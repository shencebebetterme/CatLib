/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 18:34:34 +08:00
-/
module

public import CatLib.LinearAlgebra.TraceDensity
public import CatLib.FusionRing.Analysis.Bialgebra

/-! # The three-function test for dual Schur positivity

Liu, Palcoux and Wu, Proposition 3.6. The primary Schur property makes
convolution real in the basis of atoms. Thus complex conjugation of a
positive Fourier transform is again the transform of a square.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionBialgebra
open scoped ComplexOrder Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
variable {I A : Type*} [Fintype I] [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
  (P : FusionBialgebra I A)

/-- Pointwise conjugation commutes with convolution on functions. -/
theorem star_convolution (f g : I → ℂ) :
    star (P.convolution f g) = P.convolution (star f) (star g) := by
  let b := Pi.basisFun ℂ I
  have pos (i : I) : 0 ≤ b i := by
    rw [Pi.basisFun_apply,Pi.single_nonneg]
    exact zero_le_one
  have real (i j : I) : star (P.fourier.symm (P.fourier (b i) * P.fourier (b j))) =
      P.fourier.symm (P.fourier (b i) * P.fourier (b j)) := by
    funext k
    exact Complex.conj_eq_iff_im.mpr (Complex.nonneg_iff.mp (P.schur _ _ (pos i) (pos j) k)).2.symm
  have rb (i : I) : star (b i) = b i := by rw [Pi.basisFun_apply,Pi.star_single,star_one]
  rw [← b.sum_repr f,← b.sum_repr g]
  simp only [convolution,map_sum,map_smul,Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,
    mul_smul_comm,Finset.smul_sum,star_sum,star_smul,real,rb]

theorem star_transform (x y : A) :
    star (P.fourier.symm (x * y)) =
      P.fourier.symm (P.fourier (star (P.fourier.symm x)) *
        P.fourier (star (P.fourier.symm y))) := by
  simpa only [convolution,LinearEquiv.apply_symm_apply] using
    P.star_convolution (P.fourier.symm x) (P.fourier.symm y)

theorem inverse_star (x : A) (i : I) :
    P.fourier.symm (star x) i = star (P.fourier.symm x (P.dual i)) := by
  simpa only [LinearEquiv.apply_symm_apply] using P.conjugation (P.fourier.symm x) i

theorem fourier_conjugate_star (x : A) :
    P.fourier (star (P.fourier.symm (star x))) = star (P.fourier (star (P.fourier.symm x))) := by
  apply P.fourier.symm.injective
  funext i
  rw [LinearEquiv.symm_apply_apply,P.conjugation,Pi.star_apply,P.inverse_star,Pi.star_apply]

theorem dualConvolution_star (x y : A) :
    star (P.dualConvolution x y) = P.dualConvolution (star x) (star y) := by
  apply P.fourier.symm.injective
  funext i
  rw [dualConvolution,dualConvolution,P.conjugation,LinearEquiv.symm_apply_apply,
    Pi.mul_apply,Pi.mul_apply,P.inverse_star,P.inverse_star,star_mul']

/-- The functions `J(f) ∗ f`, parametrised by `x = F(f)`. -/
def squareFunction (x : A) := P.fourier.symm (star x * x)

theorem star_squareFunction (x : A) :
    star (P.squareFunction x) = P.squareFunction (P.fourier (star (P.fourier.symm x))) := by
  rw [squareFunction,P.star_transform,P.fourier_conjugate_star,squareFunction]

/-- Plancherel evaluates the triple integral as a trace pairing. -/
theorem triple_integral (x y z : A) :
    P.integral (star (P.squareFunction x) * P.squareFunction y * P.squareFunction z) =
      P.trace (P.dualConvolution (star y * y) (star z * z) * (star x * x)) := by
  rw [mul_assoc,← P.plancherel,P.trace_positive.1]
  simp only [squareFunction,dualConvolution,LinearEquiv.apply_symm_apply,star_mul,star_star]

/-- The dual Schur condition is equivalent to nonnegativity of all cubic integrals. -/
theorem dualSchur_iff_integral : P.DualSchur ↔
    ∀ x y z : A, 0 ≤ P.integral (P.squareFunction x * P.squareFunction y * P.squareFunction z) := by
  constructor
  · intro h x y z
    obtain ⟨v,hv⟩ := h y z
    rw [← star_star (P.squareFunction x),P.star_squareFunction,P.triple_integral,hv]
    let w := P.fourier (star (P.fourier.symm x))
    have r := P.trace_positive.square_nonneg (v * star w)
    rw [star_mul,star_star,← mul_assoc,P.trace_positive.1] at r
    rw [P.trace_positive.1]
    simpa only [w,mul_assoc] using r
  · intro h y z
    let := Module.Finite.equiv P.fourier
    apply P.trace_positive.square_of_tests
    · rw [P.dualConvolution_star,star_mul,star_mul,star_star,star_star]
    · intro x
      have a := h (P.fourier (star (P.fourier.symm (star x)))) y z
      rw [← P.star_squareFunction,P.triple_integral,star_star] at a
      exact a

/-- Proposition 3.6 in function coordinates. -/
theorem dualSchur_iff_convolution : P.DualSchur ↔
    ∀ f g h : I → ℂ, 0 ≤ P.integral
      (P.convolution (P.fourier.symm (star (P.fourier f))) f *
       P.convolution (P.fourier.symm (star (P.fourier g))) g *
       P.convolution (P.fourier.symm (star (P.fourier h))) h) := by
  rw [P.dualSchur_iff_integral]
  simp only [convolution,LinearEquiv.apply_symm_apply,squareFunction]
  exact (P.fourier.surjective.forall).trans (forall_congr' fun _ =>
    P.fourier.surjective.forall.trans (forall_congr' fun _ => P.fourier.surjective.forall))

end CatLib.FusionBialgebra
