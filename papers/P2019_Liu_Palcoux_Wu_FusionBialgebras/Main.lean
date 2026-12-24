/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-16 17:12:12 +08:00
-/
module

public import CatLib.FusionCategory.LongoRehren.Normalization
public import CatLib.FusionCategory.Obstruction.Schur
public import CatLib.FusionCategory.Obstruction.TripleIntegral
public import CatLib.FusionCategory.Obstruction.UnitaryDiagonal
public import CatLib.FusionRing.Analysis.BasedBounds
public import CatLib.FusionRing.Analysis.BasedYoung
public import CatLib.FusionRing.Analysis.DualInverseSumSet
public import CatLib.FusionRing.Analysis.DualSchurYoung
public import CatLib.FusionRing.Analysis.EvenSubalgebra
public import CatLib.FusionRing.Analysis.KleinObstruction
public import CatLib.FusionRing.Analysis.LeftCoset
public import CatLib.FusionRing.Analysis.MatrixMoments
public import CatLib.FusionRing.Analysis.RestrictedYoung
public import CatLib.FusionRing.Analysis.Schur
public import CatLib.FusionRing.Analysis.SelfDualBounds
public import CatLib.FusionRing.Analysis.WeightedRegions
public import CatLib.LinearAlgebra.HolderEquality
public import CatLib.Models.FiniteGroupRepresentations.Perfect
public import CatLib.TensorCategory.Condensation.CoordinateQSystem
public import CatLib.TensorCategory.Condensation.SchurDiagonal
public import CatLib.TensorCategory.Condensation.SchurScaleExample

/-! # Fusion bialgebras and Fourier analysis

Zhengwei Liu, Sébastien Palcoux and Jinsong Wu (2019). [Source](https://arxiv.org/abs/1910.12059v5)

Construct fusion bialgebras, prove Fourier and uncertainty bounds, and derive the dual Schur obstruction for every unitary fusion category. Track the effect of the weights on equality and shifts.

[Paper 36 · scope and proofs](../../docs/papers/Fusion.md#p36)
-/

open CatLib

-- §§2.1–2.2. The canonical construction, gauge freedom and Frobenius reciprocity.
#check FusionAlgebraBasis.trace_positive
#check FusionAlgebraBasis.coeff_frobenius
#check FusionAlgebraBasis.exists_multiplicative
#check FusionAlgebraBasis.Weights.Multiplicative.unique
#check FusionAlgebraBasis.fpWeights_multiplicative
#check FusionAlgebraBasis.dimension_eq
#check FusionAlgebraBasis.dimension_mul
#check FusionAlgebraBasis.dimension_dual
#check FusionAlgebraBasis.dimension_ge_one
#check FusionAlgebraBasis.basis_op
#check FusionAlgebraBasis.Weights.positive
#check FusionAlgebraBasis.Weights.plancherel
#check FusionAlgebraBasis.Weights.bialgebra
#check FourierPair.gauge_dimension
#check FourierPair.canonical
#check FourierPair.canonical_mass
#check FourierPair.basis_ray
#check FourierPair.unique_basis
#check FourierPair.gauge_basis
#check FusionBialgebra.TwoPoint.signed_rays
#check FourierPair.reciprocity
#check FourierPair.dual_reciprocity
#check FusionBialgebra.convolutionEquiv
#check FusionBialgebra.convolutionEquiv_trace
#check FusionBialgebra.convolutionEquiv_unique

-- §§2.4–2.5. Duality, unitarity and the Verlinde formula.
#check FusionBialgebra.dualFourier_plancherel
#check FusionBialgebra.dualFourier_convolution
#check FusionBialgebra.conjugate_mul
#check FusionBialgebra.contragredient_involutive
#check FusionBialgebra.contragredient_mul
#check FusionBialgebra.dualJones_iff
#check BasedRingData.fusionBialgebra_dualJones
#check FusionBialgebra.TwoPoint.no_dual_jones
#check FourierPair.SelfDual.unitary
#check FourierPair.SelfDual.S_unitary
#check FourierPair.SelfDual.S_dual
#check FourierPair.SelfDual.symmetric_iff_square
#check FourierPair.SelfDual.symmetric_iff_matrix
#check FourierPair.SelfDual.S_mul_fusionMatrix
#check FourierPair.SelfDual.verlinde
#check FusionBialgebra.subsingleton_of_selfDual
#check FusionBialgebra.TwoPoint.balanced_symmetric

-- §3. Three tests for the Schur product property.
#check FourierPair.SelfDual.dual_schur
#check FusionBialgebra.dualSchur_of_diagonal
#check FusionBialgebra.dualSchur_iff_integral
#check FusionBialgebra.dualSchur_iff_convolution

-- Propositions 4.1 and 4.3 and Corollary 4.2. Finite faithful traces, with reciprocal exponents.
#check IsPositiveTrace.product_holder
#check IsPositiveTrace.holder_one
#check IsPositiveTrace.holder_one_eq_iff
#check IsPositiveTrace.holder_one_cases
#check IsPositiveTrace.op_mul_one_eq_iff
#check IsPositiveTrace.one_mul_op_eq_iff
#check IsPositiveTrace.holder_endpoint_strict
#check IsPositiveTrace.schatten_partial_iff
#check IsPositiveTrace.interpolate
#check IsPositiveTrace.interpolate_bilinear

-- Proposition 4.4 and Theorems 4.5–4.6.
#check FusionBialgebra.fourier_bound_iff
#check FusionBialgebra.endpoint_iff
#check FusionBialgebra.endpoint_attained
#check FusionBialgebra.endpoint_eq_one
#check FusionBialgebra.hausdorff_young_bound
#check FusionBialgebra.dual_hausdorff_young_bound
#check FusionBialgebra.hausdorff_young
#check FusionBialgebra.dual_hausdorff_young
#check FusionBialgebra.dualFourier_bounds
#check FusionBialgebra.dualFourier_sharp
#check FusionBialgebra.lower_bound_fails
#check FusionBialgebra.weighted_bounds

-- Lemma 4.7, uncertainty principles 4.8–4.11 and equality in Theorem 6.12.
#check FusionBialgebra.conjugate_norm
#check FusionBialgebra.conjugate_size
#check FusionBialgebra.donoho_stark
#check FusionBialgebra.dual_donoho_stark
#check TraceFourier.hirschman_beckner
#check TraceFourier.entropy_iff
#check TraceFourier.hausdorff_young_iff
#check FusionBialgebra.hirschman_beckner
#check FusionBialgebra.dual_hirschman_beckner
#check FusionBialgebra.entropy_extremizers
#check FusionBialgebra.hausdorff_young_extremizers
#check FusionBialgebra.renyi_uncertainty
#check FusionBialgebra.printed_renyi_fails
#check FusionBialgebra.weighted_support
#check FusionBialgebra.weighted_entropy
#check FusionBialgebra.weighted_dual_entropy
#check FusionBialgebra.weighted_extremizers
#check FusionBialgebra.weighted_renyi
#check FusionBialgebra.small_atom_uncertainty
#check FusionBialgebra.sharp_atom
#check FusionBialgebra.TwoPoint.tiny_uncertainty
#check FusionBialgebra.TwoPoint.tiny_sharp

-- §5. Young inequalities and their optimal constants.
#check FusionBialgebra.young_iff_coeff
#check FusionBialgebra.young
#check FusionBialgebra.convolution_l1_eq
#check FusionBialgebra.multiplicative_iff_l1
#check FusionBialgebra.TwoPoint.small_not_young
#check FusionBialgebra.TwoPoint.signed_cancellation
#check FusionBialgebra.dual_nonneg_iff
#check FusionBialgebra.TwoPoint.four_fails
#check FusionBialgebra.commutative_young_iff_schur
#check FusionBialgebra.dualYoung_of_selfDual
#check IsPositiveTrace.positive_iff_contraction
#check FusionBialgebra.dualYoung_of_diagonal
#check FusionBialgebra.positiveDiagonal_iff_bound
#check FusionBialgebra.dualYoung_of_positiveDiagonal
#check FusionBialgebra.DualSchur.normal_left
#check FusionBialgebra.DualSchur.dualYoung_two
#check FusionBialgebra.dual_one_iff_infty
#check FusionBialgebra.dualSchur_iff_norm
#check FusionBialgebra.dualSchur_of_young
#check FusionBialgebra.dual_young_restricted
#check FusionBialgebra.dual_young_bound
#check FusionBialgebra.dual_young_iff
#check FusionBialgebra.weighted_restricted
#check FusionBialgebra.restricted_iff
#check FusionBialgebra.TwoPoint.restricted_fails

-- Propositions 5.16–5.18 and Theorems 5.19 and 5.21. See also §7 below.
#check FusionBialgebra.support_convolution_le
#check FusionBialgebra.sum_set
#check FusionBialgebra.DualSchur.range_dualConvolution
#check FusionBialgebra.DualSchur.sum_set
#check FusionBialgebra.TwoPoint.large_sum_set

-- §6. Coordinate ideals and biprojections.
#check FusionBialgebra.biprojection_scalar
#check FusionBialgebra.Biprojection.convolution
#check FusionBialgebra.Biprojection.uncertainty
#check FusionBialgebra.biprojectionEquiv
#check FusionBialgebra.FusionSupport.restrict
#check FusionBialgebra.FusionSupport.restrict_fourier
#check FusionBialgebra.biprojectionRestriction
#check FusionBialgebra.TwoPoint.no_correspondence

-- Propositions 6.3–6.4 and Theorem 6.5 for general fusion subalgebras.
#check FunctionBlocks.coordinates
#check FusionBialgebra.IsFusionSubalgebra.of_embedding
#check FusionBialgebra.IsFusionSubalgebra.restrict
#check FusionBialgebra.IsFusionSubalgebra.restrict_fourier
#check FusionBialgebra.IsFusionSubalgebra.restrict_convolution
#check FusionBialgebra.IsFusionSubalgebra.range_decode
#check FusionBialgebra.IsFusionSubalgebra.closed_active
#check FusionBialgebra.IsFusionSubalgebra.hull_biprojection
#check FusionBialgebra.retract_biprojection
#check FusionBialgebra.recover_subalgebra
#check FusionBialgebra.IsFusionSubalgebra.inclusion_coefficient
#check FusionBialgebra.IsFusionSubalgebra.integral_iff
#check FusionBialgebra.IsFusionSubalgebra.weights_multiplicative
#check FusionBialgebra.IsFusionSubalgebra.range_iff
#check FusionBialgebra.integralSubalgebraEquiv
#check FusionBialgebra.subalgebraEquiv_criterion
#check FusionBialgebra.no_subalgebra_bijection
#check FusionBialgebra.FiniteGroup.cyclic_three

-- Lemmas 6.7 and 6.9, Proposition 6.13, Corollary 6.14 and Question 6.15.
#check FusionBialgebra.bishift_supports
#check FusionBialgebra.RightShift.range
#check FusionBialgebra.DualShift.inverse_range
#check FusionBialgebra.LeftShift.opposite
#check FusionBialgebra.Minimizer.projection_shift
#check FusionBialgebra.minimizer_iff_bishift
#check FusionBialgebra.Minimizer.bishift_criterion
#check FusionBialgebra.Minimizer.bishift_iff_differences
#check FusionBialgebra.FiniteGroup.coset_bishift_iff
#check FusionBialgebra.Klein.shift_not_minimizer
#check FusionBialgebra.Klein.support_not_partial
#check FusionBialgebra.Klein.minimizer_not_bishift
#check FusionBialgebra.FiniteGroup.range_mismatch
#check FusionBialgebra.FiniteGroup.Permutation.left_only

-- Results 6.16–6.20. The two multiplications have different matching conditions.
#check FusionBialgebra.DualSchur.dimension_le
#check FusionBialgebra.DualSchur.minimizer_iff_bishift
#check FusionBialgebra.DualYoung.minimizer_iff_bishift
#check FusionBialgebra.inverse_sum_set
#check FusionBialgebra.DualSchur.inverse_sum_set
#check FusionBialgebra.TwoPoint.large_inverse_sum_set
#check FusionBialgebra.young_extremizers
#check FusionBialgebra.young_bishifts
#check FusionBialgebra.young_bishifts_of_normal
#check FusionBialgebra.DualYoung.young_iff_bishifts
#check FusionBialgebra.FiniteGroup.dualYoung
#check FusionBialgebra.FiniteGroup.permutation_counterexample
#check FusionBialgebra.Klein.interior_counterexample
#check FusionBialgebra.DualYoung.hausdorff_young_bishift

-- Theorem 7.1 and Proposition 7.2. Convolution on endomorphisms of Frobenius algebras.
#check QuantumSchur.convolution_square
#check QuantumSchur.positive
#check QuantumSchur.convolution_mono
#check QuantumSchur.convolution_iso
#check QuantumSchur.convolution_ne_zero
#check QuantumSchur.disconnected
#check QuantumSchur.exists_pair
#check QuantumSchur.canonical_iff
#check QuantumSchur.Coordinates.canonical_multiplicative
#check QuantumSchur.scaled_counterexample

-- Proposition 7.4. The Longo–Rehren algebra and both normalizations.
#check LongoRehren.algebra
#check LongoRehren.unit_isometry
#check LongoRehren.frobenius
#check LongoRehren.special
#check LongoRehren.normalized
#check LongoRehren.projection_orthogonal
#check LongoRehren.multiplication_onb
#check LongoRehren.grothendieckModel
#check Categorification.subfactorizable
#check LongoRehren.printed_unit
#check LongoRehren.printed_mul
#check LongoRehren.printed_iff
#check LongoRehren.normalized_equivalence

-- Propositions 3.3, 5.18, 7.6 and 7.7.
#check FusionBialgebra.Subfactorizable.multiplicative
#check FusionBialgebra.Subfactorizable.positiveDiagonal
#check FusionBialgebra.Subfactorizable.dualSchur
#check FusionBialgebra.Subfactorizable.young
#check FusionBialgebra.Subfactorizable.dualYoung
#check FusionCenter.annularAverage_central
#check Unitary.unitarise_center
#check Unitary.transfer_adjoint
#check Unitary.transfer_coefficient_tensor
#check Categorification.central_positiveRow
#check Categorification.positiveRow_central
#check Categorification.unitaryFusion_positiveDiagonal
#check Categorification.unitaryFusion_dualYoung
#check Categorification.unitaryFusion_dualSchur
#check no_unitary_categorification
#check Categorification.unitary_triple_integral

-- Propositions 8.1–8.3, Corollary 8.5 and Proposition 8.10.
#check BasedRingData.coeff_square_sum
#check BasedRingData.coeff_le_ratio
#check BasedRingData.coeff_rpow
#check BasedRingData.coeff_le_min
#check BasedRingData.coeff_overlap
#check FourierPair.SelfDual.S_conjugate_power
#check FourierPair.SelfDual.S_lower_power
#check FourierPair.SelfDual.S_entry
#check FusionBialgebra.dualSchur_iff_irreducible
#check BasedRingData.dualSchur_iff_irreducible
#check BasedRingData.matrix_moment_nonneg
#check BasedRingData.dualSchur_iff
#check Categorification.unitary_dualSchur
#check no_unitaryRibbon_categorification
#check FiniteGroupRepresentations.lineClass_count
#check FiniteGroupRepresentations.perfect_iff_lineClass_count
