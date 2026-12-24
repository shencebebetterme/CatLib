/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 23:29:30 +08:00
-/
import papers.P2019_Liu_Palcoux_Wu_FusionBialgebras.Main

/-! # Fourier endpoints, entropy and simultaneous equality -/

noncomputable section
open CatLib
open scoped Classical ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {I A : Type*} [Fintype I] [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]

variable [FiniteDimensional ℂ A] (P : FusionBialgebra I A)

example (c : ℝ) : P.transform.Bound c ↔
    ∀ x y, P.trace_positive.schatten 0 (P.dualConvolution x y) ≤ c *
      (P.trace_positive.schatten (1/2) x * P.trace_positive.schatten (1/2) y) :=
  (P.endpoint_iff c).trans (P.restricted_iff c).symm

example {x : I → ℂ} (n : P.lpNorm (1/2) x = 1) :
    -2 * Real.log P.endpoint ≤
      P.integral_positive.entropy x + P.trace_positive.entropy (P.fourier x) := by
  have h := P.weighted_entropy x
  rw [n] at h
  simpa using h

example {x : I → ℂ} (n : x ≠ 0) :
    P.endpoint ^ 2 * P.size x * P.trace_positive.size (P.fourier x) = 1 ↔
      P.trace_positive.schatten (1-3/4) (P.fourier x) =
        P.endpoint ^ (2*(3/4:ℝ)-1) * P.lpNorm (3/4) x :=
  (P.weighted_extremizers n (a := 3/4) (by norm_num)).out 2 4

#print axioms IsPositiveTrace.product_holder
#print axioms IsPositiveTrace.holder_one
#print axioms IsPositiveTrace.holder_one_eq_iff
#print axioms IsPositiveTrace.holder_one_cases
#print axioms IsPositiveTrace.op_mul_one_eq_iff
#print axioms IsPositiveTrace.one_mul_op_eq_iff
#print axioms IsPositiveTrace.holder_endpoint_strict
#print axioms IsPositiveTrace.schatten_partial_iff
#print axioms IsPositiveTrace.interpolate
#print axioms IsPositiveTrace.interpolate_bilinear
#print axioms FusionBialgebra.fourier_bound_iff
#print axioms FusionBialgebra.endpoint_iff
#print axioms FusionBialgebra.endpoint_attained
#print axioms FusionBialgebra.endpoint_eq_one
#print axioms FusionBialgebra.hausdorff_young_bound
#print axioms FusionBialgebra.dual_hausdorff_young_bound
#print axioms FusionBialgebra.hausdorff_young
#print axioms FusionBialgebra.dual_hausdorff_young
#print axioms FusionBialgebra.dualFourier_bounds
#print axioms FusionBialgebra.dualFourier_sharp
#print axioms FusionBialgebra.lower_bound_fails
#print axioms FusionBialgebra.weighted_bounds
#print axioms FusionBialgebra.conjugate_norm
#print axioms FusionBialgebra.conjugate_size
#print axioms FusionBialgebra.donoho_stark
#print axioms FusionBialgebra.dual_donoho_stark
#print axioms TraceFourier.hirschman_beckner
#print axioms TraceFourier.entropy_iff
#print axioms TraceFourier.hausdorff_young_iff
#print axioms FusionBialgebra.hirschman_beckner
#print axioms FusionBialgebra.dual_hirschman_beckner
#print axioms FusionBialgebra.entropy_extremizers
#print axioms FusionBialgebra.hausdorff_young_extremizers
#print axioms FusionBialgebra.renyi_uncertainty
#print axioms FusionBialgebra.printed_renyi_fails
#print axioms FusionBialgebra.weighted_support
#print axioms FusionBialgebra.weighted_entropy
#print axioms FusionBialgebra.weighted_dual_entropy
#print axioms FusionBialgebra.weighted_extremizers
#print axioms FusionBialgebra.weighted_renyi
#print axioms FusionBialgebra.small_atom_uncertainty
#print axioms FusionBialgebra.sharp_atom
#print axioms FusionBialgebra.TwoPoint.tiny_uncertainty
#print axioms FusionBialgebra.TwoPoint.tiny_sharp
