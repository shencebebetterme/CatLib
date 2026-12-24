/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 23:29:30 +08:00
-/
import papers.P2019_Liu_Palcoux_Wu_FusionBialgebras.Main

/-! # Young inequalities, inverse sum sets and the obstruction to a bishift -/

noncomputable section
open CatLib
open scoped Classical ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {I A : Type*} [Fintype I] [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]

open FusionBialgebra

example (P : FusionBialgebra I A) (m : P.weights.Multiplicative) (f g : I → ℂ) :
    P.lpNorm (1/2) (P.convolution f g) ≤ P.lpNorm (3/4) f * P.lpNorm (3/4) g :=
  P.young m (by norm_num) (by norm_num) (by norm_num) (by norm_num) f g

example {P : FusionBialgebra I A} {S : Submodule ℂ (I → ℂ)} (h : P.IsFusionSubalgebra S)
    (m : P.weights.Multiplicative) :
    h.restrict.weights.Multiplicative ∧
      ((∃ b, P.Biprojection b ∧ S = coordinateIdeal (Function.support b)) ↔
        h.IntegralInclusion) :=
  ⟨h.weights_multiplicative m,h.range_iff_integral m⟩

example (P : FusionBialgebra I A) (e : P.FusionSubalgebras ≃ {b // P.Biprojection b}) :
    P.HasDualJones :=
  P.dualJones_of_multiplicative (subalgebraEquiv_criterion.mp ⟨e⟩).1

variable [FiniteDimensional ℂ A] {P : FusionBialgebra I A}

example (h : P.PositiveDiagonal) (p q : A) (hp : IsStarProjection p) (hq : IsStarProjection q)
    (np : p ≠ 0) (nq : q ≠ 0) :
    P.trace_positive.size (P.dualConvolution p q) = P.trace_positive.size p ↔
      IsStarProjection ((P.trace_positive.size q : ℂ)⁻¹ • P.dualConvolution p q) :=
  ((P.dualSchur_of_young (P.dualYoung_of_positiveDiagonal h)).inverse_sum_set
    hp hq np nq).out 1 2

example (h : P.transform.Bound 1) {x : I → ℂ} (m : P.Minimizer x) :
    (∃ b, P.Bishift b x) ↔ Function.support (P.inverseRange x) ⊆ P.standardAtoms :=
  m.bishift_criterion h

open scoped CatLib.FusionBialgebra.FiniteGroup in
example : let R := Klein.heavyDifference.bialgebra
    R.transform.Bound 1 ∧ ∃ x, R.Minimizer x ∧ ¬ ∃ b, R.Bishift b x :=
  ⟨Klein.minimizer_not_bishift.1,_,Klein.minimizer_not_bishift.2.1,
    Klein.minimizer_not_bishift.2.2.2.2.2⟩

#print axioms FusionBialgebra.young_iff_coeff
#print axioms FusionBialgebra.young
#print axioms FusionBialgebra.convolution_l1_eq
#print axioms FusionBialgebra.multiplicative_iff_l1
#print axioms FusionBialgebra.TwoPoint.small_not_young
#print axioms FusionBialgebra.TwoPoint.signed_cancellation
#print axioms FusionBialgebra.dual_nonneg_iff
#print axioms FusionBialgebra.TwoPoint.four_fails
#print axioms FusionBialgebra.commutative_young_iff_schur
#print axioms FusionBialgebra.dualYoung_of_selfDual
#print axioms IsPositiveTrace.positive_iff_contraction
#print axioms FusionBialgebra.dualYoung_of_diagonal
#print axioms FusionBialgebra.positiveDiagonal_iff_bound
#print axioms FusionBialgebra.dualYoung_of_positiveDiagonal
#print axioms FusionBialgebra.DualSchur.normal_left
#print axioms FusionBialgebra.DualSchur.dualYoung_two
#print axioms FusionBialgebra.dual_one_iff_infty
#print axioms FusionBialgebra.dualSchur_iff_norm
#print axioms FusionBialgebra.dualSchur_of_young
#print axioms FusionBialgebra.dual_young_restricted
#print axioms FusionBialgebra.dual_young_bound
#print axioms FusionBialgebra.dual_young_iff
#print axioms FusionBialgebra.weighted_restricted
#print axioms FusionBialgebra.restricted_iff
#print axioms FusionBialgebra.TwoPoint.restricted_fails
#print axioms FusionBialgebra.support_convolution_le
#print axioms FusionBialgebra.sum_set
#print axioms FusionBialgebra.DualSchur.range_dualConvolution
#print axioms FusionBialgebra.DualSchur.sum_set
#print axioms FusionBialgebra.TwoPoint.large_sum_set
#print axioms FusionBialgebra.biprojection_scalar
#print axioms FusionBialgebra.Biprojection.convolution
#print axioms FusionBialgebra.Biprojection.uncertainty
#print axioms FusionBialgebra.biprojectionEquiv
#print axioms FusionBialgebra.FusionSupport.restrict
#print axioms FusionBialgebra.FusionSupport.restrict_fourier
#print axioms FusionBialgebra.biprojectionRestriction
#print axioms FusionBialgebra.TwoPoint.no_correspondence
#print axioms FunctionBlocks.coordinates
#print axioms FusionBialgebra.IsFusionSubalgebra.of_embedding
#print axioms FusionBialgebra.IsFusionSubalgebra.restrict
#print axioms FusionBialgebra.IsFusionSubalgebra.restrict_fourier
#print axioms FusionBialgebra.IsFusionSubalgebra.restrict_convolution
#print axioms FusionBialgebra.IsFusionSubalgebra.range_decode
#print axioms FusionBialgebra.IsFusionSubalgebra.closed_active
#print axioms FusionBialgebra.IsFusionSubalgebra.hull_biprojection
#print axioms FusionBialgebra.retract_biprojection
#print axioms FusionBialgebra.recover_subalgebra
#print axioms FusionBialgebra.IsFusionSubalgebra.inclusion_coefficient
#print axioms FusionBialgebra.IsFusionSubalgebra.integral_iff
#print axioms FusionBialgebra.IsFusionSubalgebra.weights_multiplicative
#print axioms FusionBialgebra.IsFusionSubalgebra.range_iff
#print axioms FusionBialgebra.integralSubalgebraEquiv
#print axioms FusionBialgebra.subalgebraEquiv_criterion
#print axioms FusionBialgebra.no_subalgebra_bijection
#print axioms FusionBialgebra.FiniteGroup.cyclic_three
#print axioms FusionBialgebra.bishift_supports
#print axioms FusionBialgebra.RightShift.range
#print axioms FusionBialgebra.DualShift.inverse_range
#print axioms FusionBialgebra.LeftShift.opposite
#print axioms FusionBialgebra.Minimizer.projection_shift
#print axioms FusionBialgebra.minimizer_iff_bishift
#print axioms FusionBialgebra.Minimizer.bishift_criterion
#print axioms FusionBialgebra.Minimizer.bishift_iff_differences
#print axioms FusionBialgebra.FiniteGroup.coset_bishift_iff
#print axioms FusionBialgebra.Klein.shift_not_minimizer
#print axioms FusionBialgebra.Klein.support_not_partial
#print axioms FusionBialgebra.Klein.minimizer_not_bishift
#print axioms FusionBialgebra.FiniteGroup.range_mismatch
#print axioms FusionBialgebra.FiniteGroup.Permutation.left_only
#print axioms FusionBialgebra.DualSchur.dimension_le
#print axioms FusionBialgebra.DualSchur.minimizer_iff_bishift
#print axioms FusionBialgebra.DualYoung.minimizer_iff_bishift
#print axioms FusionBialgebra.inverse_sum_set
#print axioms FusionBialgebra.DualSchur.inverse_sum_set
#print axioms FusionBialgebra.TwoPoint.large_inverse_sum_set
#print axioms FusionBialgebra.young_extremizers
#print axioms FusionBialgebra.young_bishifts
#print axioms FusionBialgebra.young_bishifts_of_normal
#print axioms FusionBialgebra.DualYoung.young_iff_bishifts
#print axioms FusionBialgebra.FiniteGroup.dualYoung
#print axioms FusionBialgebra.FiniteGroup.permutation_counterexample
#print axioms FusionBialgebra.Klein.interior_counterexample
#print axioms FusionBialgebra.DualYoung.hausdorff_young_bishift
