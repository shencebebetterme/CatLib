/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 19:42:30 +08:00
-/
module

public import CatLib.HopfAlgebra.HigherIndicators.Returns
public import CatLib.HopfAlgebra.HigherIndicators.RationalCenter
public import CatLib.HopfAlgebra.HigherIndicators.InducedCharacter
public import CatLib.HopfAlgebra.HigherIndicators.Winding
public import CatLib.HopfAlgebra.HigherIndicators.WindingContraction
public import CatLib.HopfAlgebra.HigherIndicators.SequencePermutation
public import CatLib.HopfAlgebra.HigherIndicators.Indecomposable

/-! # Kashina, Sommerhäuser and Zhu, On Higher Frobenius-Schur Indicators -/

open CatLib CatLib.HigherIndicator

-- §2. Normalized integral, tensor coordinates and rotation.
#check regular_trace
#check integral_mem
#check integral_norm
#check integral_mul
#check regular_integral
#check dual_trace
#check cyclic
#check Words.sum_diagonal
#check Words.sum_cyclic
#check tensorRep
#check tensorRep_apply
#check character
#check indicator
#check projection_sq
#check rotation_commutes
#check trace_projection
#check first_projected
#check averaging
#check mem_invariants
#check HigherIndicator.multiplicity
#check rotation_period
#check HigherIndicator.first

-- §3. The canonical tensor, module exponent, Galois action and Cauchy's theorem.
#check canonical_power
#check moduleExponent
#check exponent_test
#check moduleExponent_dvd
#check regular_exponent
#check coeff_power
#check coeff_order
#check exponent_ne_zero
#check second
#check periodic
#check at_zero
#check finite_order_trace_spectrum
#check PeriodicTrace.power
#check PeriodicTrace.separate
#check PeriodicTrace.coprime
#check integer_of_large
#check integer_of_squarefree
#check galois_rotation
#check galois_indicator
#check coprime_value
#check regular_power
#check regular_multiplicity
#check prime_order_trace_reduction
#check cauchy_split
#check HigherIndicator.cauchy
#check prime_dvd_iff

-- §4. First occurrence of the tensor unit.
#check mult_cast
#check mult_eq
#check character_moment
#check exponent_mult
#check order_spec
#check order_le
#check order_le_exponent
#check Frobenius.first_trace
#check order_bounds

-- §5. Character degree, return periods, Hopf images and spectral index.
#check degree_le
#check order_le_degree
#check order_le_characterSpace
#check BasedRingData.dvd_period
#check BasedRingData.dual_reachable
#check BasedRingData.returns_modEq
#check BasedRingData.return_phase
#check BasedRingData.peripheral_iff_return
#check BasedRingData.index_eq_returnPeriod
#check HopfImage.fiber_exact
#check HopfImage.quotient_apply
#check HopfImage.quotient_surjective
#check HopfImage.kernel
#check HopfImage.groupLike_of_simple
#check HopfImage.power_scalar
#check HopfImage.scalar_root
#check HopfImage.phase_exists
#check HopfImage.scalarEquiv
#check HopfImage.index
#check HopfImage.scalar_iff_central
#check HopfImage.power_character
#check HopfImage.mult_hom
#check HopfImage.tau_mult
#check HopfImage.index_dvd_iff
#check HopfImage.index_dvd_order
#check HopfImage.index_dvd_moduleExponent
#check HopfImage.index_dvd_exponent

-- §6. Character fields and the induced trace formula.
#check FusionCenter.sMatrix_mem_of_period
#check FusionCenter.characters_of_period
#check CharacterSubfields.decomposition
#check CharacterSubfields.center_surjective
#check CharacterSubfields.rational_decomposition
#check double_characters
#check rational_double
#check GrothendieckRing.rationalCentralForget_surjective
#check rational_center
#check induced_orbit
#check induction_property
#check induced_central
#check drinfeld_action
#check third
#check average_central
#check average_fixed
#check average_trace
#check double_semisimple
#check double_normalized
#check pairing_apply
#check induced_character

-- §§1.2–1.3 and 2.3, arbitrary permutation powers and coprime windings.
#check Sweedler.ordered_slots
#check Sweedler.transfer
#check Sweedler.delta
#check Sweedler.evaluate
#check Sweedler.conv_algebra
#check Sweedler.coproduct
#check Sweedler.coproduct_apply
#check Sweedler.cross
#check Sweedler.cross_pack
#check Sweedler.multiply_apply
#check Sweedler.power
#check Sweedler.power_id
#check Sweedler.grid_multiply
#check Sweedler.iterate
#check Sweedler.power_one
#check Sweedler.Index
#check Sweedler.Index.mul_val
#check Sweedler.Index.act_mul
#check Sweedler.Index.act_one
#check Words.matrix_paths
#check Words.matrix_cycle
#check Words.winding
#check Words.winding_succ
#check Words.matrix_winding
#check Words.product_rotate_pow
#check HigherIndicator.ordinary
#check leg_delta
#check character_legs
#check trace_winding
#check first_winding
#check galois_winding

-- §§2.1–2.2, centrality and contractions.
#check Sweedler.Cocomm
#check Sweedler.Cocomm.swap
#check Sweedler.shift
#check Sweedler.shift_delta
#check Sweedler.Cocomm.rotate
#check Sweedler.Cocomm.translate
#check Sweedler.columns_apply
#check Sweedler.columns_prod
#check Sweedler.delta_power
#check Sweedler.binary_delta
#check Sweedler.trace_shift
#check Sweedler.Cocomm.contract
#check Sweedler.interleave
#check Sweedler.slide_inner
#check Sweedler.slide_outer
#check HigherIndicator.integral_cocomm
#check HigherIndicator.slide_left
#check HigherIndicator.slide_right
#check HigherIndicator.winding_central
#check HigherIndicator.ordinary_central
#check HigherIndicator.winding_contract
#check HigherIndicator.dual_cocomm_iff
#check HigherIndicator.contract_cocomm

-- §§1.4–1.6, sequence normalization, permutation homomorphism and powers.
#check Sweedler.Sequence.entries_mul
#check Sweedler.Sequence.head_mul
#check Sweedler.Sequence.normalizeFrom
#check Sweedler.Sequence.normalized_mul
#check Sweedler.Sequence.normal_normalized
#check Sweedler.Sequence.Normal.fixed
#check Sweedler.Sequence.chains
#check Sweedler.Sequence.normalize
#check Sweedler.Sequence.normalize_chain
#check Sweedler.Sequence.step
#check Sweedler.Sequence.step_scale
#check Sweedler.Sequence.encodeFrom
#check Sweedler.Sequence.encode_degree
#check Sweedler.Sequence.permutation
#check Sweedler.Sequence.permutation_pair
#check Sweedler.Sequence.act_mul
#check Sweedler.Sequence.act_single
#check Sweedler.Sequence.act_pair

-- §§5.1–5.2, annihilators and indecomposable blocks.
#check MatrixComponents.Indecomposable
#check MatrixComponents.Linked
#check MatrixComponents.indecomposable_iff
#check MatrixComponents.blocks
#check MatrixComponents.block_indecomposable
#check BasedRingData.linked_symm
#check BasedRingData.left_blocks
#check BasedRingData.powerGenerates_iff_indecomposable
#check HopfImage.tensor_annihilator
#check HopfImage.power_annihilator
#check HopfImage.joint
#check HopfImage.joint_hopf
#check HopfImage.joint_iff
#check HopfImage.joint_greatest
#check HopfImage.acts_iff
#check HopfImage.generated_iff
#check HopfImage.InnerFaithful
#check HopfImage.innerFaithful_iff_joint
#check HopfImage.innerFaithful_iff_generates
#check HopfImage.characterMatrix_apply
#check HopfImage.innerFaithful_iff
#check HopfImage.character_blocks
#check HopfImage.innerFaithful_iff_short
#check HopfImage.innerFaithful_iff_irreducible
#check HopfImage.order_le_simples
