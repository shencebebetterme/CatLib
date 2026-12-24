/-
Copyright (c) 2026 shence.
Authors: shence
Created: 2026-12-24 23:29:30 +08:00
-/
import papers.P2019_Liu_Palcoux_Wu_FusionBialgebras.Main

/-! # Fusion bases, trace rescaling and the dual Jones projection -/

noncomputable section
open CatLib
open scoped Classical ComplexOrder
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {I A : Type*} [Fintype I] [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]

example (Q : FourierPair I A) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (Q.gauge ha hb).fusionBasis.basis = Q.fusionBasis.basis ∧
      Q.canonical.integral 1 = Q.dimension :=
  ⟨Q.gauge_basis ha hb,Q.canonical_mass⟩

example (P : FusionBialgebra I A) :
    P.HasDualJones ↔ P.weights.Multiplicative := by
  rw [P.dualJones_iff,P.multiplicative_iff_norm]

example (P : FusionBialgebra I A) (D : P.toFourierPair.SelfDual) (i j : I) : i = j :=
  (FusionBialgebra.subsingleton_of_selfDual D).elim i j

example (B : FusionAlgebraBasis I A) (w : B.Weights) (m : w.Multiplicative) (i : I) :
    w.value i = B.dimension i :=
  (m.unique B.fpWeights_multiplicative i).trans (B.dimension_eq i).symm

#print axioms FusionAlgebraBasis.trace_positive
#print axioms FusionAlgebraBasis.coeff_frobenius
#print axioms FusionAlgebraBasis.exists_multiplicative
#print axioms FusionAlgebraBasis.Weights.Multiplicative.unique
#print axioms FusionAlgebraBasis.fpWeights_multiplicative
#print axioms FusionAlgebraBasis.dimension_eq
#print axioms FusionAlgebraBasis.dimension_mul
#print axioms FusionAlgebraBasis.dimension_dual
#print axioms FusionAlgebraBasis.dimension_ge_one
#print axioms FusionAlgebraBasis.basis_op
#print axioms FusionAlgebraBasis.Weights.positive
#print axioms FusionAlgebraBasis.Weights.plancherel
#print axioms FusionAlgebraBasis.Weights.bialgebra
#print axioms FourierPair.gauge_dimension
#print axioms FourierPair.canonical
#print axioms FourierPair.canonical_mass
#print axioms FourierPair.basis_ray
#print axioms FourierPair.unique_basis
#print axioms FourierPair.gauge_basis
#print axioms FusionBialgebra.TwoPoint.signed_rays
#print axioms FourierPair.reciprocity
#print axioms FourierPair.dual_reciprocity
#print axioms FusionBialgebra.convolutionEquiv
#print axioms FusionBialgebra.convolutionEquiv_trace
#print axioms FusionBialgebra.convolutionEquiv_unique
#print axioms FusionBialgebra.dualFourier_plancherel
#print axioms FusionBialgebra.dualFourier_convolution
#print axioms FusionBialgebra.conjugate_mul
#print axioms FusionBialgebra.contragredient_involutive
#print axioms FusionBialgebra.contragredient_mul
#print axioms FusionBialgebra.dualJones_iff
#print axioms BasedRingData.fusionBialgebra_dualJones
#print axioms FusionBialgebra.TwoPoint.no_dual_jones
#print axioms FourierPair.SelfDual.unitary
#print axioms FourierPair.SelfDual.S_unitary
#print axioms FourierPair.SelfDual.S_dual
#print axioms FourierPair.SelfDual.symmetric_iff_square
#print axioms FourierPair.SelfDual.symmetric_iff_matrix
#print axioms FourierPair.SelfDual.S_mul_fusionMatrix
#print axioms FourierPair.SelfDual.verlinde
#print axioms FusionBialgebra.subsingleton_of_selfDual
#print axioms FusionBialgebra.TwoPoint.balanced_symmetric
#print axioms FourierPair.SelfDual.dual_schur
#print axioms FusionBialgebra.dualSchur_of_diagonal
#print axioms FusionBialgebra.dualSchur_iff_integral
#print axioms FusionBialgebra.dualSchur_iff_convolution
