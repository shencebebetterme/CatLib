/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 20:31:08 +08:00
-/
module

public import CatLib.LinearAlgebra.SchattenOperator
public import CatLib.FusionRing.Analysis.FunctionNorm

/-! # Exact endpoint constant of a fusion Fourier transform

Liu–Palcoux–Wu, Proposition 4.4. At arbitrary atom masses the best
constant is the largest ratio of intrinsic dimension to weight.
This follows by testing the endpoint estimate on the atoms.
-/

@[expose] public section
noncomputable section
namespace CatLib
open scoped Classical ComplexOrder
open Finset
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
variable {I A : Type*} [Fintype I] [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    [FiniteDimensional ℂ A]

namespace FusionBialgebra
variable (P : FusionBialgebra I A)

theorem bound_iff (C : ℝ) :
    P.transform.Bound C ↔ ∀ f, P.trace_positive.schatten 0 (P.fourier f) ≤ C * P.lpNorm 1 f := by
  change (∀ f, P.trace_positive.schatten 0 (P.fourier f) ≤
    C * P.integral_positive.schatten 1 f) ↔ _
  simp_rw [P.function_norm (by simp : (1:ℝ) ∈ Set.Icc 0 1)]

theorem bound_of_young {C : ℝ} (hC : 0 ≤ C) (h : P.Young C) : P.transform.Bound C := by
  apply (P.bound_iff C).mpr
  intro f
  apply P.trace_positive.op_le_of_left (mul_nonneg hC (P.lpNorm_one_nonneg _))
  intro y
  obtain ⟨g,rfl⟩ := P.fourier.surjective y
  rw [← P.fourier_convolution,P.fourier_two,P.fourier_two,mul_assoc]
  exact h 1 (1/2) (1/2) (by simp) (by norm_num) (by norm_num) rfl f g

theorem bound_of_multiplicative (m : P.weights.Multiplicative) : P.transform.Bound 1 :=
  P.bound_of_young zero_le_one (P.young_of_multiplicative m)

theorem atom_op_le {C : ℝ} (h : P.transform.Bound C) (i : I) :
    P.trace_positive.schatten 0 (P.atom i) ≤ C * P.weight i := by
  have b := (P.bound_iff C).mp h (point i)
  rw [P.fourier_point,P.trace_positive.schatten_smul (by simp),
    Complex.norm_of_nonneg (P.weight_pos _).le,P.lpNorm_point,measure,sq,
    mul_left_comm C] at b
  exact le_of_mul_le_mul_left b (P.weight_pos _)

theorem bound_of_atom {C : ℝ} (h : ∀ i, P.trace_positive.schatten 0 (P.atom i) ≤
    C * P.weight i) : P.transform.Bound C := by
  apply (P.bound_iff C).mpr
  intro f
  conv_lhs => rw [expand_points f,map_sum]
  refine le_trans (P.trace_positive.schatten_sum _ _ (by simp)) ?_
  rw [P.lpNorm_one,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [map_smul,P.fourier_point,P.trace_positive.schatten_smul (by simp),
    P.trace_positive.schatten_smul (by simp),Complex.norm_of_nonneg (P.weight_pos _).le,measure]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h i) (P.weight_pos i).le)
    (norm_nonneg _)).trans_eq
  ring

theorem dual_bound {C : ℝ} (hC : 0 ≤ C) (h : P.transform.Bound C) : P.dualTransform.Bound C := by
  intro y
  have t : P.integral_positive.schatten 0 (P.fourier.symm y) ≤
      C * P.trace_positive.schatten 1 y := h.inverse hC y
  change P.integral_positive.schatten 0 (P.dualFourier y) ≤ _
  rw [P.function_norm (by simp),P.dualFourier_norm,← P.function_norm (by simp)]
  exact t

end FusionBialgebra

theorem FusionAlgebraBasis.basis_op (B : FusionAlgebraBasis I A) (i : I) :
    B.trace_positive.schatten 0 (B.basis i) = B.dimension i := by
  rw [B.dimension_eq]
  have m := B.fourierPair.multiplicative_iff_norm.mpr
    (B.fourierPair.dualJones_iff.mp B.fourierPair_dualJones)
  have a := B.fourierPair.atom_op_le (B.fourierPair.bound_of_multiplicative m) i
  rw [fourierPair,B.fpWeights.bialgebra_atom,one_mul,B.fpWeights.bialgebra_weight] at a
  apply le_antisymm a
  have n : B.fpWeights.fourier 1 ≠ 0 := by
    intro z
    have u := B.fpWeights.sum_trace
    rw [z,map_zero] at u
    exact zero_ne_one u
  simpa only [Complex.norm_of_nonneg (B.fpWeights.pos _).le] using
    B.trace_positive.eigen_le_op n (B.fpWeights_multiplicative.basis_sum i)

theorem IsPositiveTrace.schatten_congr {s t : A →ₗ[ℂ] ℂ} (hs : IsPositiveTrace s)
    (ht : IsPositiveTrace t) (e : s = t) : hs.schatten = ht.schatten := by subst t; rfl

namespace FusionBialgebra
variable (P : FusionBialgebra I A)

theorem atom_op (i : I) :
    P.trace_positive.schatten 0 (P.atom i) = P.fusionBasis.dimension i := by
  rw [← P.fusionBasis.basis_op,
    P.fusionBasis.trace_positive.schatten_congr P.trace_positive P.fusionBasis_trace]
  exact congrArg _ (P.atomBasis_apply i).symm

theorem fourier_bound_iff (C : ℝ) :
    P.transform.Bound C ↔ ∀ i, P.fusionBasis.dimension i ≤ C * P.weight i := by
  simp_rw [← P.atom_op]
  exact ⟨P.atom_op_le,P.bound_of_atom⟩

theorem fourier_infty (m : P.weights.Multiplicative) (f : I → ℂ) :
    P.trace_positive.schatten 0 (P.fourier f) ≤ P.lpNorm 1 f := by
  simpa using (P.bound_iff _).mp (P.bound_of_multiplicative m) f

theorem dualFourier_infty (m : P.weights.Multiplicative) (x : A) :
    ‖P.dualFourier x‖ ≤ P.trace_positive.schatten 1 x := by
  have t : P.integral_positive.schatten 0 (P.dualFourier x) ≤ 1 * P.trace_positive.schatten 1 x :=
    P.dual_bound zero_le_one (P.bound_of_multiplicative m) x
  rwa [P.function_norm (by simp),P.lpNorm_infty,one_mul] at t

end FusionBialgebra
end CatLib
