/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 19:42:30 +08:00
-/
module

import CatLib.HopfAlgebra.HigherIndicators.Returns
import CatLib.HopfAlgebra.HigherIndicators.Second
import CatLib.HopfAlgebra.HigherIndicators.RationalCenter
import CatLib.HopfAlgebra.HigherIndicators.InducedCharacter
import CatLib.HopfAlgebra.HigherIndicators.Winding
import CatLib.HopfAlgebra.HigherIndicators.WindingContraction
import CatLib.HopfAlgebra.HigherIndicators.SequencePermutation
import CatLib.HopfAlgebra.HigherIndicators.Indecomposable

/-! # Kashina, Sommerhäuser and Zhu, On Higher Frobenius-Schur Indicators -/

open CatLib CatLib.HigherIndicator

-- §2. Normalized integral, tensor coordinates and rotation.
#print axioms regular_trace
#print axioms integral_mem
#print axioms integral_norm
#print axioms integral_mul
#print axioms regular_integral
#print axioms dual_trace
#print axioms cyclic
#print axioms Words.sum_diagonal
#print axioms Words.sum_cyclic
#print axioms tensorRep
#print axioms tensorRep_apply
#print axioms character
#print axioms indicator
#print axioms projection_sq
#print axioms rotation_commutes
#print axioms trace_projection
#print axioms first_projected
#print axioms averaging
#print axioms mem_invariants
#print axioms HigherIndicator.multiplicity
#print axioms rotation_period
#print axioms HigherIndicator.first

-- §3. The canonical tensor, module exponent, Galois action and Cauchy's theorem.
#print axioms canonical_power
#print axioms moduleExponent
#print axioms exponent_test
#print axioms moduleExponent_dvd
#print axioms regular_exponent
#print axioms coeff_power
#print axioms coeff_order
#print axioms exponent_ne_zero
#print axioms second
#print axioms periodic
#print axioms at_zero
#print axioms finite_order_trace_spectrum
#print axioms PeriodicTrace.power
#print axioms PeriodicTrace.separate
#print axioms PeriodicTrace.coprime
#print axioms integer_of_large
#print axioms integer_of_squarefree
#print axioms galois_rotation
#print axioms galois_indicator
#print axioms coprime_value
#print axioms regular_power
#print axioms regular_multiplicity
#print axioms prime_order_trace_reduction
#print axioms cauchy_split
#print axioms HigherIndicator.cauchy
#print axioms prime_dvd_iff

-- §4. First occurrence of the tensor unit.
#print axioms mult_cast
#print axioms mult_eq
#print axioms character_moment
#print axioms exponent_mult
#print axioms order_spec
#print axioms order_le
#print axioms order_le_exponent
#print axioms Frobenius.first_trace
#print axioms order_bounds

-- §5. Character degree, return periods, Hopf images and spectral index.
#print axioms degree_le
#print axioms order_le_degree
#print axioms order_le_characterSpace
#print axioms BasedRingData.dvd_period
#print axioms BasedRingData.dual_reachable
#print axioms BasedRingData.returns_modEq
#print axioms BasedRingData.return_phase
#print axioms BasedRingData.peripheral_iff_return
#print axioms BasedRingData.index_eq_returnPeriod
#print axioms HopfImage.fiber_exact
#print axioms HopfImage.quotient_apply
#print axioms HopfImage.quotient_surjective
#print axioms HopfImage.kernel
#print axioms HopfImage.groupLike_of_simple
#print axioms HopfImage.power_scalar
#print axioms HopfImage.scalar_root
#print axioms HopfImage.phase_exists
#print axioms HopfImage.scalarEquiv
#print axioms HopfImage.index
#print axioms HopfImage.scalar_iff_central
#print axioms HopfImage.power_character
#print axioms HopfImage.mult_hom
#print axioms HopfImage.tau_mult
#print axioms HopfImage.index_dvd_iff
#print axioms HopfImage.index_dvd_order
#print axioms HopfImage.index_dvd_moduleExponent
#print axioms HopfImage.index_dvd_exponent

-- §6. Character fields and the induced trace formula.
#print axioms FusionCenter.sMatrix_mem_of_period
#print axioms FusionCenter.characters_of_period
#print axioms CharacterSubfields.decomposition
#print axioms CharacterSubfields.center_surjective
#print axioms CharacterSubfields.rational_decomposition
#print axioms double_characters
#print axioms rational_double
#print axioms GrothendieckRing.rationalCentralForget_surjective
#print axioms rational_center
#print axioms induced_orbit
#print axioms induction_property
#print axioms induced_central
#print axioms drinfeld_action
#print axioms third
#print axioms average_central
#print axioms average_fixed
#print axioms average_trace
#print axioms double_semisimple
#print axioms double_normalized
#print axioms pairing_apply
#print axioms induced_character

-- §§1.2–1.3 and 2.3, arbitrary permutation powers and coprime windings.
#print axioms Sweedler.ordered_slots
#print axioms Sweedler.transfer
#print axioms Sweedler.delta
#print axioms Sweedler.evaluate
#print axioms Sweedler.conv_algebra
#print axioms Sweedler.coproduct
#print axioms Sweedler.coproduct_apply
#print axioms Sweedler.cross
#print axioms Sweedler.cross_pack
#print axioms Sweedler.multiply_apply
#print axioms Sweedler.power
#print axioms Sweedler.power_id
#print axioms Sweedler.grid_multiply
#print axioms Sweedler.iterate
#print axioms Sweedler.power_one
#print axioms Sweedler.Index
#print axioms Sweedler.Index.mul_val
#print axioms Sweedler.Index.act_mul
#print axioms Sweedler.Index.act_one
#print axioms Words.matrix_paths
#print axioms Words.matrix_cycle
#print axioms Words.winding
#print axioms Words.winding_succ
#print axioms Words.matrix_winding
#print axioms Words.product_rotate_pow
#print axioms HigherIndicator.ordinary
#print axioms leg_delta
#print axioms character_legs
#print axioms trace_winding
#print axioms first_winding
#print axioms galois_winding

-- §§2.1–2.2, centrality and contractions.
#print axioms Sweedler.Cocomm
#print axioms Sweedler.Cocomm.swap
#print axioms Sweedler.shift
#print axioms Sweedler.shift_delta
#print axioms Sweedler.Cocomm.rotate
#print axioms Sweedler.Cocomm.translate
#print axioms Sweedler.columns_apply
#print axioms Sweedler.columns_prod
#print axioms Sweedler.delta_power
#print axioms Sweedler.binary_delta
#print axioms Sweedler.trace_shift
#print axioms Sweedler.Cocomm.contract
#print axioms Sweedler.interleave
#print axioms Sweedler.slide_inner
#print axioms Sweedler.slide_outer
#print axioms HigherIndicator.integral_cocomm
#print axioms HigherIndicator.slide_left
#print axioms HigherIndicator.slide_right
#print axioms HigherIndicator.winding_central
#print axioms HigherIndicator.ordinary_central
#print axioms HigherIndicator.winding_contract
#print axioms HigherIndicator.dual_cocomm_iff
#print axioms HigherIndicator.contract_cocomm

-- §§1.4–1.6, sequence normalization, permutation homomorphism and powers.
#print axioms Sweedler.Sequence.entries_mul
#print axioms Sweedler.Sequence.head_mul
#print axioms Sweedler.Sequence.normalizeFrom
#print axioms Sweedler.Sequence.normalized_mul
#print axioms Sweedler.Sequence.normal_normalized
#print axioms Sweedler.Sequence.Normal.fixed
#print axioms Sweedler.Sequence.chains
#print axioms Sweedler.Sequence.normalize
#print axioms Sweedler.Sequence.normalize_chain
#print axioms Sweedler.Sequence.step
#print axioms Sweedler.Sequence.step_scale
#print axioms Sweedler.Sequence.encodeFrom
#print axioms Sweedler.Sequence.encode_degree
#print axioms Sweedler.Sequence.permutation
#print axioms Sweedler.Sequence.permutation_pair
#print axioms Sweedler.Sequence.act_mul
#print axioms Sweedler.Sequence.act_single
#print axioms Sweedler.Sequence.act_pair

-- §§5.1–5.2, annihilators and indecomposable blocks.
#print axioms MatrixComponents.Indecomposable
#print axioms MatrixComponents.Linked
#print axioms MatrixComponents.indecomposable_iff
#print axioms MatrixComponents.blocks
#print axioms MatrixComponents.block_indecomposable
#print axioms BasedRingData.linked_symm
#print axioms BasedRingData.left_blocks
#print axioms BasedRingData.powerGenerates_iff_indecomposable
#print axioms HopfImage.tensor_annihilator
#print axioms HopfImage.power_annihilator
#print axioms HopfImage.joint
#print axioms HopfImage.joint_hopf
#print axioms HopfImage.joint_iff
#print axioms HopfImage.joint_greatest
#print axioms HopfImage.acts_iff
#print axioms HopfImage.generated_iff
#print axioms HopfImage.InnerFaithful
#print axioms HopfImage.innerFaithful_iff_joint
#print axioms HopfImage.innerFaithful_iff_generates
#print axioms HopfImage.characterMatrix_apply
#print axioms HopfImage.innerFaithful_iff
#print axioms HopfImage.character_blocks
#print axioms HopfImage.innerFaithful_iff_short
#print axioms HopfImage.innerFaithful_iff_irreducible
#print axioms HopfImage.order_le_simples

-- The field, Hopf algebra and simple module may live in different universes.
example (H V : Type*) [Ring H] [HopfAlgebra ℂ H] [FiniteDimensional ℂ H]
    [IsSemisimpleRing H] [AddCommGroup V] [Module ℂ V] [Module H V]
    [IsScalarTower ℂ H V] [IsSimpleModule H V] :
    indicator ℂ (Algebra.lsmul ℂ ℂ V : H →ₐ[ℂ] Module.End ℂ V) 2 = 0 ↔
      ¬ ∃ e : V ≃ₗ[ℂ] Module.Dual ℂ V,
        ∀ (a : H) (v w : V), e (a • v) w = e v (HopfAlgebra.antipode ℂ a • w) :=
  two_eq_zero_iff H V

#print axioms indicator_eq
#print axioms two_eq_zero_iff
#print axioms two_eq_one_iff
#print axioms two_trichotomy_and_neg_one
