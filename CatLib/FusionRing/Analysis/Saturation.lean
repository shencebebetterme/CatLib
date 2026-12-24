/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 20:35:14 +08:00
-/
module

public import CatLib.FusionRing.Analysis.Bishift
public import CatLib.FusionRing.Analysis.FixedSupport

/-! # Pointwise saturation at a support minimizer

Let `q` be the range of `F x`, `z = F⁻¹ q` and `d` the support of
`x`. The identity `z ∗ x = x` forces equality in the bound for the
coefficients of `z` on every difference of two atoms of `d`.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionBialgebra
open scoped Classical ComplexOrder
open Finset WeightedLp
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
variable {I A : Type*} [Fintype I] [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    (P : FusionBialgebra I A)

theorem modulus_convolution (x y : I → ℂ) :
    modulus (P.convolution x y) ≤ P.convolution (modulus x) (modulus y) := by
  intro i
  have h := P.convolution_bound x y i
  have e := P.convolution_bound_eq (modulus_nonneg x) (modulus_nonneg y) i
  simp only [modulus_norm] at e
  have n := P.convolution_nonneg (modulus_nonneg x) (modulus_nonneg y) i
  rw [modulus,Complex.le_def,Complex.ofReal_re,Complex.ofReal_im,← norm_eq_re n]
  exact ⟨le_of_mul_le_mul_left (h.trans_eq e.symm) (P.measure_pos i),
    (Complex.nonneg_iff.mp n).2⟩

theorem lpNorm_square (z : I → ℂ) : P.lpNorm 1 (star z * z) = P.lpNorm (1/2) z ^ 2 := by
  rw [P.lpNorm_one,lpNorm,lp_two_sq P.measure_pos]
  simp only [Pi.mul_apply,Pi.star_apply,norm_mul,norm_star,sq]

theorem integral_modulus (x : I → ℂ) : P.integral (modulus x) = (P.lpNorm 1 x : ℂ) := by
  simp only [P.integral_sum,modulus,P.lpNorm_one,measure,Complex.ofReal_sum,Complex.ofReal_mul,
    Complex.ofReal_pow]

theorem flat_of_one {x : I → ℂ} (e : P.lpNorm 1 x = ‖x‖ * P.size x) :
    modulus x = (‖x‖ : ℂ) • supportProj x := by
  apply P.eq_of_lpNorm_one (modulus_nonneg x)
  · intro i
    by_cases h : x i = 0
    · simp [modulus,supportProj,indicator,h]
    rw [Pi.smul_apply,smul_eq_mul,show supportProj x i = 1 from indicator_eq_one.mpr h,mul_one]
    exact Complex.real_le_real.mpr (norm_le_pi_norm x i)
  · rw [P.lpNorm_modulus,P.lpNorm_one_smul (norm_nonneg _),e,mul_comm]
    rfl

variable [FiniteDimensional ℂ A]

theorem inverse_projection_le (m : P.weights.Multiplicative) {q : A} (hq : IsStarProjection q) :
    modulus (P.fourier.symm q) ≤ ((P.trace q).re : ℂ) • (1 : I → ℂ) := by
  have e := P.dualFourier_infty m q
  rw [← P.lpNorm_infty,P.dualFourier_norm,P.lpNorm_infty,P.trace_positive.schatten_one_projection hq] at e
  intro i
  rw [Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one,modulus]
  exact Complex.real_le_real.mpr ((norm_le_pi_norm _ _).trans e)

def fourierRange (x : I → ℂ) : A := P.trace_positive.rangeProj (P.fourier x)

def inverseRange (x : I → ℂ) : I → ℂ := P.fourier.symm (P.fourierRange x)

theorem fourierRange_projection (x : I → ℂ) : IsStarProjection (P.fourierRange x) :=
  P.trace_positive.range_projection _

theorem inverseRange_fixed (x : I → ℂ) : P.convolution (P.inverseRange x) x = x := by
  rw [convolution,inverseRange,LinearEquiv.apply_symm_apply,fourierRange,
    P.trace_positive.range_mul,LinearEquiv.symm_apply_apply]

theorem inverseRange_square (x : I → ℂ) :
    P.lpNorm 1 (star (P.inverseRange x) * P.inverseRange x) =
      P.trace_positive.size (P.fourier x) := by
  rw [P.lpNorm_square,← P.fourier_two,inverseRange,LinearEquiv.apply_symm_apply,
    P.trace_positive.schatten_two_projection (P.fourierRange_projection _)]
  rfl

def differences (x : I → ℂ) :=
  P.convolution (supportProj x) (P.adjoint (supportProj x))

namespace Minimizer
variable {P} {x : I → ℂ} (h : P.Minimizer x) (m : P.weights.Multiplicative)
include h m

theorem saturated {j : I} (hj : P.differences x j ≠ 0) :
    ‖P.inverseRange x j‖ = P.trace_positive.size (P.fourier x) := by
  let z := P.inverseRange x
  let r := P.trace_positive.size (P.fourier x)
  let g := (r : ℂ) • (1 : I → ℂ)
  have le : modulus z ≤ g := P.inverse_projection_le m (P.fourierRange_projection _)
  have e : P.convolution g (modulus x) = (‖x‖ : ℂ) • (1 : I → ℂ) := by
    unfold g
    rw [P.smul_convolution,P.one_convolution m,P.integral_modulus,
      h.one_eq (P.bound_of_multiplicative m),smul_smul,← Complex.ofReal_mul,
      mul_comm r, mul_assoc,show P.size x * r = 1 from h,mul_one]
  have a := P.modulus_convolution z x
  rw [show P.convolution z x = x from P.inverseRange_fixed _] at a
  obtain ⟨k,l,hk,hl,t⟩ := P.convolution_ne (show
    P.convolution (supportProj x) (P.adjoint (supportProj x)) j ≠ 0 from hj)
  have sat : P.convolution (g-modulus z) (modulus x) k = 0 := by
    have v := P.convolution_nonneg (sub_nonneg.mpr le) (modulus_nonneg x) k
    have w : modulus x k = P.convolution g (modulus x) k := by
      rw [e,P.flat_of_one (h.one_eq (P.bound_of_multiplicative m)),Pi.smul_apply,
        Pi.smul_apply,show supportProj x k = 1 from indicator_eq_one.mpr (supportProj_ne.mp hk),
        Pi.one_apply]
    have u := a k
    rw [w] at u
    refine le_antisymm ?_ v
    rw [convolution,map_sub,sub_mul,map_sub,Pi.sub_apply]
    exact sub_nonpos.mpr u
  have c : (g-modulus z) j = 0 := by
    by_contra n
    apply (P.convolution_ne_iff (sub_nonneg.mpr le) (modulus_nonneg x) k).mpr
      ⟨j,P.dual l,n,?_,by rwa [← P.kernel_right k l j]⟩ sat
    exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr
      (supportProj_ne.mp ((P.adjoint_support _ _).mp hl)))
  rw [Pi.sub_apply,sub_eq_zero] at c
  change ‖z j‖ = r
  exact Complex.ofReal_injective (by simpa only [g,Pi.smul_apply,Pi.one_apply,smul_eq_mul,mul_one,
    modulus] using c.symm)

end Minimizer
end CatLib.FusionBialgebra
