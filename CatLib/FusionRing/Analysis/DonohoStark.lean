/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 20:32:26 +08:00
-/
module

public import CatLib.FusionRing.Analysis.FourierBound
public import CatLib.LinearAlgebra.TraceExtremal

/-! # Support uncertainty and extremal bi-partial isometries

Liu–Palcoux–Wu, Theorem 4.8 and Theorem 6.12 (2)–(3).
Use the endpoint bound, which follows from the standard weights.
The inverse and dual transforms have the same extremal norms.
-/

@[expose] public section
noncomputable section
namespace CatLib
open scoped Classical ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
variable {A B : Type*} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    [FiniteDimensional ℂ A]

namespace FusionBialgebra
variable {I : Type*} [Fintype I] (P : FusionBialgebra I A)

def Minimizer (x : I → ℂ) : Prop :=
  P.size x * P.trace_positive.size (P.fourier x) = 1

theorem donoho_stark_bound {C : ℝ} (hc : 0 ≤ C) (h : P.transform.Bound C)
    {x : I → ℂ} (nx : x ≠ 0) :
    1 ≤ C ^ 2 * P.size x * P.trace_positive.size (P.fourier x) := by
  rw [← P.function_size]
  exact h.uncertainty hc nx

theorem donoho_stark (m : P.weights.Multiplicative) {x : I → ℂ} (nx : x ≠ 0) :
    1 ≤ P.size x * P.trace_positive.size (P.fourier x) := by
  simpa using P.donoho_stark_bound zero_le_one (P.bound_of_multiplicative m) nx

theorem dual_donoho_stark (m : P.weights.Multiplicative) {x : A} (nx : x ≠ 0) :
    1 ≤ P.trace_positive.size x * P.size (P.dualFourier x) := by
  rw [P.dualFourier_size,mul_comm]
  have n : P.fourier.symm x ≠ 0 :=
    fun e => nx (P.fourier.symm.injective (e.trans (map_zero _).symm))
  simpa only [LinearEquiv.apply_symm_apply] using P.donoho_stark m n

variable {P} {x : I → ℂ}

theorem Minimizer.nonzero (h : P.Minimizer x) : x ≠ 0 := by
  intro e
  unfold Minimizer at h
  rw [e,map_zero,P.trace_positive.size_zero,mul_zero] at h
  exact zero_ne_one h

theorem minimizer_iff_extremal (h : P.transform.Bound 1) (nx : x ≠ 0) :
    P.Minimizer x ↔ P.transform.Extremal x := by
  rw [P.transform.extremal_iff h nx,Minimizer,← P.function_size]
  rfl

theorem Minimizer.one_eq (h : P.Minimizer x) (b : P.transform.Bound 1) :
    P.lpNorm 1 x = ‖x‖ * P.size x := by
  have a := (minimizer_iff_extremal b h.nonzero).mp h
  have e := (P.integral_positive.support_partial_iff x).mpr a.partial_source
  rwa [P.function_norm (by simp),P.function_norm (by simp),P.lpNorm_infty,P.function_size] at e

theorem Minimizer.forward (h : P.Minimizer x) (b : P.transform.Bound 1) :
    P.trace_positive.schatten 0 (P.fourier x) = P.lpNorm 1 x :=
  ((minimizer_iff_extremal b h.nonzero).mp h).forward.trans (P.function_norm (by simp) x)

theorem Minimizer.backward (h : P.Minimizer x) (b : P.transform.Bound 1) :
    ‖x‖ = P.trace_positive.schatten 1 (P.fourier x) := by
  rw [← P.lpNorm_infty,← P.function_norm (by simp)]
  exact ((minimizer_iff_extremal b h.nonzero).mp h).backward

end FusionBialgebra
end CatLib
