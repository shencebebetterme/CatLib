/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 20:29:01 +08:00
-/
module

public import CatLib.LinearAlgebra.TraceFourier
public import CatLib.FusionRing.Analysis.ProjectionTransport
public import CatLib.FusionRing.Analysis.DualFourier

/-! # Function and Schatten norms of a fusion bialgebra

On the commutative side the tracial norms and range projections are
the weighted function norms and indicators of nonzero coordinates.
The dual Fourier transform differs from the inverse by an isometry.
-/

@[expose] public section
noncomputable section
namespace CatLib.FusionBialgebra
open scoped Classical ComplexOrder
open Finset WeightedLp
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {I A : Type*}

def pointFrame (I : Type*) : PartialFrame I (I → ℂ) where
  vec := point
  nonzero := point_ne_zero
  partial_iso i := by rw [point_star,(point_projection _).isIdempotentElem.eq,(point_projection _).isIdempotentElem.eq]
  left := by
    intro i j h
    rw [point_star,point_mul,point_apply,ite_eq_right h.symm,zero_smul]
  right := by
    intro i j h
    rw [point_star,point_mul,point_apply,ite_eq_right h.symm,zero_smul]

theorem pointFrame_source (i : I) : (pointFrame I).source i = point i := by
  change star (point i) * point i = _
  rw [point_star,point_mul,point_self,one_smul]

variable [Fintype I] [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    (P : FusionBialgebra I A)

theorem pointFrame_combine (f : I → ℂ) : (pointFrame I).combine f = f := (expand_points f).symm

theorem pointFrame_mass : (pointFrame I).mass P.integral = P.measure := by
  funext i
  rw [PartialFrame.mass,pointFrame_source,← P.measure_integral,Complex.ofReal_re]

theorem function_norm {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (x : I → ℂ) :
    P.integral_positive.schatten a x = P.lpNorm a x := by
  conv_lhs => rw [← pointFrame_combine x,P.integral_positive.schatten_combine ha,P.pointFrame_mass]
  rfl

theorem function_range (x : I → ℂ) : P.integral_positive.rangeProj x = supportProj x := by
  apply P.integral_positive.range_unique (indicator_projection _)
  intro u
  rw [funext_iff,funext_iff]
  apply forall_congr'
  intro i
  simp only [Pi.mul_apply,indicator,Function.mem_support]
  split
  · rename_i n
    rw [mul_one]
    conv_rhs => rw [← mul_left_inj' n,one_mul]
  · simp_all only [not_ne_iff,mul_zero]

theorem function_size (x : I → ℂ) : P.integral_positive.size x = P.size x := by
  apply Complex.ofReal_injective
  rw [P.integral_positive.size_cast,P.function_range,P.size_integral]

theorem size_star (x : I → ℂ) : P.size (star x) = P.size x := by
  rw [← P.function_size,← P.function_size,P.integral_positive.size_star]

def transform : TraceFourier P.integral P.trace :=
  ⟨P.integral_positive,P.trace_positive,P.fourier,P.plancherel⟩

def dualTransform : TraceFourier P.trace P.integral :=
  ⟨P.trace_positive,P.integral_positive,P.dualFourier,P.dualFourier_plancherel⟩

theorem dualFourier_norm (a : ℝ) (x : A) :
    P.lpNorm a (P.dualFourier x) = P.lpNorm a (P.fourier.symm x) := by
  rw [lpNorm,lpNorm,lp,lp]
  split
  · have e (r : ℝ) (hr : 0 ≤ r) :
        ‖P.dualFourier x‖ ≤ r ↔ ‖P.fourier.symm x‖ ≤ r := by
      rw [pi_norm_le_iff_of_nonneg hr,pi_norm_le_iff_of_nonneg hr]
      simp_rw [P.dualFourier_apply]
      exact ⟨fun h i => by simpa only [P.dual_involutive i] using h (P.dual i),fun h i => h (P.dual i)⟩
    exact le_antisymm ((e _ (norm_nonneg _)).mpr le_rfl) ((e _ (norm_nonneg _)).mp le_rfl)
  congr 1
  conv_rhs => rw [← Equiv.sum_comp P.dual]
  simp only [P.dualFourier_apply,P.measure_dual]

theorem dualFourier_size (x : A) :
    P.size (P.dualFourier x) = P.size (P.fourier.symm x) := by
  have h : P.dualFourier x = star (P.adjoint (P.fourier.symm x)) := by
    ext1 i
    rw [P.dualFourier_apply,Pi.star_apply,P.adjoint_apply,star_star]
  rw [h,P.size_star,P.size_adjoint]

variable [FiniteDimensional ℂ A]

theorem fourier_two (f : I → ℂ) : P.trace_positive.schatten (1/2) (P.fourier f) =
    P.lpNorm (1/2) f := (P.transform.isometry f).trans (P.function_norm (by norm_num) _)

theorem dualFourier_two (x : A) : P.lpNorm (1/2) (P.dualFourier x) =
    P.trace_positive.schatten (1/2) x :=
  (P.function_norm (by norm_num) _).symm.trans (P.dualTransform.isometry x)

end CatLib.FusionBialgebra
