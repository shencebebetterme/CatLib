/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-17 21:18:41 +08:00
-/
import CatLib.FusionCategory.Grading.DimensionFields
import CatLib.Modular.LinearGalois
import CatLib.FusionCategory.Witt.DimensionField
import CatLib.FusionCategory.SuperWitt.Anisotropic
import CatLib.Models.SlTwo.Fields.Verlinde
import CatLib.Models.WZW.Fields.Nonreal
import CatLib.Models.WZW.Fields.TypeADimension
import CatLib.Models.WZW.Fields.TypeAVerlinde
import CatLib.Models.WZW.Fields.TypeCLow
import CatLib.Models.WZW.Fields.TypeDOdd
import CatLib.Models.WZW.Fields.TypeDEven
import CatLib.Models.WZW.Fields.TypeDGap
import CatLib.Models.WZW.Fields.TypeDLevels
import CatLib.Models.WZW.Fields.TypeBLevels
import CatLib.Models.WZW.Fields.TypeE6Two
import CatLib.Models.WZW.Fields.TypeE6Three
import CatLib.Models.WZW.Fields.TypeE6One
import CatLib.Models.WZW.Fields.TypeGOne
import CatLib.Models.WZW.Fields.TypeFFour
import CatLib.Models.WZW.Fields.TypeE8Five
import CatLib.Models.WZW.Fields.TypeE7One
import CatLib.Models.WZW.Fields.GlobalTable
import CatLib.Models.WZW.Fields.PrimePower
import CatLib.Models.WZW.Fields.TypeAAdjoint
import CatLib.Models.WZW.Fields.TypeCAdjoint
import CatLib.Models.WZW.Fields.TypeE8Adjoint
import CatLib.Models.WZW.Fields.TypeGAdjoint
import CatLib.Models.WZW.Fields.TypeFAdjoint
import CatLib.Models.WZW.Fields.TypeE6Adjoint
import CatLib.Models.WZW.Fields.TypeE7Adjoint
import CatLib.Models.WZW.Fields.AdjointSubcategory
import CatLib.Models.WZW.ExceptionalTwo.Factorization

/-! # Dimension fields, tensor generators and the dimensional grading -/

open CategoryTheory CatLib IntermediateField

variable {k : Type*} [Field k] [IsAlgClosed k] {C : Type*} [Category* C]
    [FusionCategory k C]

example {X : C} (gen : IsTensorGenerator X) (Y : C) :
    (fusionFPDim k Y : ℂ) ∈ ℚ⟮(fusionFPDim k X : ℂ)⟯ :=
  gen.fpDim_mem k Y

example [Fintype (SimpleClass C)] (S : ClosedSimpleClasses k C) :
    (S.fpDim : ℂ) ∈ ℚ⟮(fusionGlobalFPDim (C := C) k : ℂ)⟯ :=
  S.fpDim_mem_globalFPField

-- Lemma 1.1 and Propositions 1.3–1.5.
#print axioms PositiveBasis.fpDim_summands_mem
#print axioms PositiveBasis.fpDim_mem_of_occurs
#print axioms BasedRingData.sum_sq_mem_globalFPField
#print axioms ClosedSimpleClasses.fpDim_mem_globalFPField
#print axioms BasedRingData.fpDim_sq_mem_globalFPField
#print axioms BasedRingData.fpDim_totallyReal

-- Propositions 1.6 and 1.7. Support and generation on the positive cone.
#print axioms BasedRingData.fpDim_mem_iff_support
#print axioms BasedRingData.fpDim_closed
#print axioms dimensionSubcategory_iff
#print axioms BasedRingData.simpleFPField_eq_of_powerGenerates
#print axioms IsTensorGenerator.fpDim_mem

-- Propositions 1.8 and 1.9. The relative Galois group and its characters.
#print axioms BasedRingData.dimension_isGalois
#print axioms BasedRingData.dimensionGal_sq
#print axioms BasedRingData.triple_mem_globalFPField
#print axioms BasedRingData.signGrading_faithful
#print axioms BasedRingData.exists_galois_dimension_grading
#print axioms BasedRingData.dimension_degree_dvd_two
#print axioms BasedRingData.globalFPField_eq_of_odd

-- Proposition 2.1 and Corollary 2.2.
#print axioms dvd_carmichaelBound_iff
#print axioms carmichael_bound_eq
#print axioms orderOf_dvd_carmichaelBound
#print axioms FusionCenter.columnField_abelian
#print axioms FusionCenter.columnExponent_fixes
#print axioms FusionCenter.squaredGaloisSymmetry
#print axioms FusionCenter.normalized_twist_order_dvd
#print axioms FusionCenter.centralCharge_order_dvd
#print axioms FusionCenter.normalized_twist_bound
#print axioms FusionCenter.centralCharge_bound_of_linear
#print axioms FusionCenter.centralCharge_projective_bound
#print axioms FusionCenter.twistProduct_bound
#print axioms FusionCenter.centralCharge_det
#print axioms FusionCenter.centralCharge_bound_of_rank

example (x : WittGroup ℂ) (σ : ℂ ≃+* ℂ) (K : IntermediateField ℚ ℂ) :
    Witt.conjugate σ x ∈ Witt.dimensionSubgroup ℂ K ↔ x ∈ Witt.dimensionSubgroup ℂ K :=
  Witt.conjugate_mem_dimensionSubgroup_iff σ K x

-- Lemmas 3.2–3.3. Connected étale algebras, right modules and local modules.
#print axioms BasedRingData.fpDim_mem_of_mul_global
#print axioms fusionFPDim_mem_of_mul_global
#print axioms etale_fpDim_mem_globalFPField
#print axioms RightModules.globalFPDim_mem_globalFPField
#print axioms LocalModules.globalFPDim_mem_globalFPField

-- Lemmas 3.6–3.7 and Proposition 3.8. The Witt field and its subgroups.
#print axioms Witt.Reduces.fpField_le
#print axioms Witt.dimensionField_eq
#print axioms Witt.dimensionField_finite
#print axioms Witt.dimensionField_le_iff
#print axioms Witt.dimensionSubgroup
#print axioms Witt.dimensionSubgroup_mono
#print axioms Witt.rationalSubgroup_le
#print axioms Witt.dimensionSubgroup_inf
#print axioms Witt.conjugate_mem_dimensionSubgroup_iff
#print axioms Witt.dimensionField_conjugate

-- Propositions 3.10, 3.12 and Corollary 3.11. Super-Witt reduction.
#print axioms adjoint_mem_dimension
#print axioms dimension_centralizer_radical
#print axioms SuperCenter.dimension_mem
#print axioms dimension_mem_of_no_symmetric
#print axioms TensorFunctor.centralizes_rightAdjoint
#print axioms TensorFunctor.full_of_superCenter
#print axioms SuperWitt.relativeEmbedding
#print axioms SuperWitt.centralInduction
#print axioms SuperWitt.inductionOver
#print axioms SuperWitt.condensationProduct
#print axioms SuperWitt.condensation
#print axioms SuperWitt.condensation_dim
#print axioms SuperWitt.height_drop
#print axioms SuperWitt.anisotropic_representative
#print axioms SuperWitt.trivial_tannakian
#print axioms SuperWitt.dimension_representative

-- Lemma 4.6, the A₁ fields in Figure 1 and Proposition 4.7, and Lemma 4.8.
#print axioms SlTwo.Field.channel
#print axioms SlTwo.Field.even_iff
#print axioms SlTwo.Field.odd_iff
#print axioms SlTwo.qdim_field
#print axioms SlTwo.sine_ratio_field
#print axioms FusionCenter.separates_rows
#print axioms FusionCenter.verlindeField_le_iff
#print axioms SlTwo.Field.matrix_mem
#print axioms SlTwo.SU2.odd_level
#print axioms SlTwo.SU2.global_field
#print axioms SlTwo.SU2.simple_field
#print axioms SlTwo.SU2.verlinde
#print axioms SlTwo.SU2.fields

-- Proposition 4.7. Nonreal Verlinde fields in odd type D and type E₆.
#print axioms CatLib.FusionCenter.verlindeField_real_iff
#print axioms CatLib.WZW.DynkinType.charge_class
#print axioms CatLib.WZW.DynkinType.nonselfdual_of_class
#print axioms CatLib.WZW.DynkinType.nonselfdual_D
#print axioms CatLib.WZW.DynkinType.nonselfdual_E₆
#print axioms CatLib.WZW.nonreal
#print axioms CatLib.WZW.nonreal_D
#print axioms CatLib.WZW.nonreal_E₆

-- Squared sine ratios, the Weyl bounds and Figure 1 for all type A models.
#print axioms SlTwo.qdim_sq_mem
#print axioms SlTwo.qdim_sq_field
#print axioms SlTwo.sine_ratio_sq_field
#print axioms WZW.quantumModel_positive
#print axioms WZW.quantumModel_fpDim
#print axioms WZW.quantumModel_character
#print axioms WZW.eigenvalueField_le_iff
#print axioms WZW.probe_mem
#print axioms WZW.Weight.qdim_cyclotomic
#print axioms WZW.global_le_iff
#print axioms WZW.simple_le_iff
#print axioms WZW.field_bounds
#print axioms WZW.TypeA.vector_character
#print axioms WZW.TypeA.vector_qdim
#print axioms WZW.TypeA.vector_field
#print axioms WZW.TypeA.dimension_fields

-- Equations (43)–(44) and Proposition 4.7 in type A, rank at least two and level at least three.
#print axioms mem_of_fixed_complex
#print axioms WZW.cyclotomic_eq_of_fixed
#print axioms WZW.zeta_alternatives
#print axioms WZW.TypeA.rows_sum
#print axioms WZW.TypeA.pair_formula
#print axioms WZW.TypeA.pair_degree
#print axioms WZW.TypeA.character_coset
#print axioms WZW.TypeA.eigenvalueField_le
#print axioms WZW.TypeA.permute_letters
#print axioms WZW.TypeA.letter_distance
#print axioms WZW.TypeA.fix_v
#print axioms WZW.TypeA.fix_initial
#print axioms WZW.TypeA.fix_u
#print axioms WZW.TypeA.verlinde

-- Type C. Figure 1 with the additional exception (2,2), and Proposition 4.7.
#print axioms WZW.real_mem
#print axioms WZW.real_upper
#print axioms WZW.triple_mem
#print axioms WZW.Near.shrink
#print axioms WZW.Near.signed
#print axioms WZW.TypeC.longest_neg
#print axioms WZW.TypeC.charge_eq
#print axioms WZW.TypeC.value_mem
#print axioms WZW.TypeC.eigenvalueField_le
#print axioms WZW.TypeC.conjugate_dimensions
#print axioms WZW.TypeC.probe_point
#print axioms WZW.TypeC.kernel_action
#print axioms WZW.TypeC.restriction
#print axioms WZW.TypeC.simple_field
#print axioms WZW.TypeC.verlinde
#print axioms WZW.TypeC.global_field
#print axioms WZW.TypeC.vector_sum
#print axioms WZW.TypeC.square_field
#print axioms WZW.TypeC.level_one
#print axioms WZW.TypeC.two_two_square
#print axioms WZW.TypeC.two_two

-- Type D, Figure 1 and the full cyclotomic correction to Proposition 4.7.
#print axioms WZW.TypeD.vector_qdim
#print axioms WZW.TypeD.spin_entry
#print axioms WZW.TypeD.global_field
#print axioms WZW.TypeD.real_lower
#print axioms WZW.TypeD.four_pair
#print axioms WZW.TypeD.weyl_signed
#print axioms WZW.TypeD.cube_coord
#print axioms WZW.TypeD.spin_sum
#print axioms WZW.TypeD.spin_product
#print axioms WZW.TypeD.phase_eq
#print axioms WZW.TypeD.upper
#print axioms WZW.TypeD.odd_verlinde

-- Proposition 4.7, even type D.
#print axioms WZW.TypeD.charge_even
#print axioms WZW.TypeD.dot_even
#print axioms WZW.TypeD.even_upper
#print axioms WZW.TypeD.even_verlinde

-- Type D simple dimensions and an additional family of exceptions to Proposition 4.7.
#print axioms WZW.real_double_ne
#print axioms WZW.TypeD.triangular_even
#print axioms WZW.TypeD.phase_vacuum
#print axioms WZW.TypeD.vacuum_parity
#print axioms WZW.TypeD.small_simple
#print axioms WZW.TypeD.combined_qdim
#print axioms WZW.TypeD.large_simple
#print axioms WZW.TypeD.simple_field
#print axioms WZW.TypeD.verlinde_ne_simple

-- Type D at levels one and two, including equation (33).
#print axioms WZW.odd_product
#print axioms WZW.even_product
#print axioms WZW.Bounds.summand
#print axioms WZW.Bounds.fields
#print axioms WZW.TypeD.toggle_phase
#print axioms WZW.TypeD.spin_dimension
#print axioms WZW.TypeD.half_spin
#print axioms WZW.TypeD.half_spin_sq
#print axioms WZW.TypeD.spin_one
#print axioms WZW.TypeD.spin_two
#print axioms WZW.TypeD.vector_one
#print axioms WZW.TypeD.vector_two
#print axioms WZW.TypeD.field_bound
#print axioms WZW.TypeD.level_one
#print axioms WZW.TypeD.level_two

-- Type B, Figure 1, equation (30) and Proposition 4.7.
#print axioms WZW.spin_odd_product
#print axioms WZW.spin_even_product
#print axioms WZW.TypeB.vector_qdim
#print axioms WZW.TypeB.spin_qdim
#print axioms WZW.TypeB.global_field
#print axioms WZW.TypeB.four_pair
#print axioms WZW.TypeB.opposition
#print axioms WZW.TypeB.charge_eq
#print axioms WZW.TypeB.upper
#print axioms WZW.TypeB.even_upper
#print axioms WZW.TypeB.spin_flip
#print axioms WZW.TypeB.odd_simple
#print axioms WZW.TypeB.fields
#print axioms WZW.TypeB.spin_sq
#print axioms WZW.TypeB.spin_one
#print axioms WZW.TypeB.spin_two
#print axioms WZW.TypeB.field_bound
#print axioms WZW.TypeB.level_one
#print axioms WZW.TypeB.level_two

-- Character field stabilizers and the level two exception in E₆.
#print axioms WZW.ScaledForm.pairing
#print axioms WZW.ScaledForm.phase
#print axioms WZW.ScaledForm.upper
#print axioms WZW.ScaledForm.eval_reflect
#print axioms WZW.ScaledForm.eval_word
#print axioms WZW.ScaledForm.action
#print axioms WZW.ScaledForm.fixed
#print axioms WZW.ScaledForm.moved
#print axioms WZW.power_exists
#print axioms WZW.powerField_eq
#print axioms WZW.powerField_ne
#print axioms WZW.TypeE6.upper
#print axioms WZW.TypeE6.level_two_verlinde
#print axioms WZW.TypeE6.level_two_gap

-- The level three exception in E₆.
#print axioms WZW.TypeE6.level_three_verlinde
#print axioms WZW.TypeE6.level_three_gap

-- Equation (36), Figure 1 and the corrected E₆ Verlinde fields outside levels two and three.
#print axioms WZW.qint_odd
#print axioms WZW.Realized.lower
#print axioms WZW.fixes_power
#print axioms WZW.TypeE6.vector_qdim
#print axioms WZW.TypeE6.simple_generator
#print axioms WZW.TypeE6.simple_upper
#print axioms WZW.TypeE6.vector_one
#print axioms WZW.TypeE6.vector_two
#print axioms WZW.TypeE6.vector_three
#print axioms WZW.TypeE6.vector_four
#print axioms WZW.TypeE6.level_one
#print axioms WZW.TypeE6.level_two
#print axioms WZW.TypeE6.level_three
#print axioms WZW.TypeE6.global_field
#print axioms WZW.TypeE6.simple_field
#print axioms WZW.TypeE6.first_probe
#print axioms WZW.TypeE6.third_probe
#print axioms WZW.TypeE6.difference
#print axioms WZW.TypeE6.asymmetric
#print axioms WZW.TypeE6.probe_fix
#print axioms WZW.TypeE6.verlinde
#print axioms WZW.TypeE6.level_one_verlinde

-- Type G₂, including equation (34) and the extra level-four exception to Figure 1 and Proposition 4.7.
#print axioms WZW.affine_iff_phases
#print axioms WZW.ScaledForm.phase_power
#print axioms WZW.ScaledForm.orbit
#print axioms WZW.ScaledForm.real
#print axioms WZW.ScaledForm.gap
#print axioms WZW.square_summand
#print axioms WZW.TypeG.vector_sum
#print axioms WZW.TypeG.generates
#print axioms WZW.TypeG.real_upper
#print axioms WZW.TypeG.preserves
#print axioms WZW.TypeG.Preserves.rigid
#print axioms WZW.TypeG.generic
#print axioms WZW.TypeG.verlinde
#print axioms WZW.TypeG.level_one_square
#print axioms WZW.TypeG.level_three_square
#print axioms WZW.TypeG.level_four_square
#print axioms WZW.TypeG.level_four_qdim
#print axioms WZW.TypeG.level_one
#print axioms WZW.TypeG.level_three
#print axioms WZW.TypeG.level_four
#print axioms WZW.TypeG.level_four_gap
#print axioms WZW.TypeG.counterexample
#print axioms WZW.TypeG.level_one_verlinde

-- Type F₄ at every positive level.
#print axioms WZW.TypeF.form
#print axioms WZW.TypeF.vector_dimension
#print axioms WZW.TypeF.generates
#print axioms WZW.TypeF.preserves
#print axioms WZW.TypeF.generic
#print axioms WZW.TypeF.verlinde
#print axioms WZW.TypeF.vector_polynomial
#print axioms WZW.TypeF.vector_one
#print axioms WZW.TypeF.vector_three
#print axioms WZW.TypeF.level_one
#print axioms WZW.TypeF.level_three
#print axioms WZW.TypeF.level_one_verlinde
#print axioms WZW.TypeF.trace_eq
#print axioms WZW.TypeF.cubic
#print axioms WZW.TypeF.level_four

-- Type E₈ at every positive level.
#print axioms WZW.SignedHeight.stable
#print axioms WZW.fixes_real_iff
#print axioms WZW.fixes_signed
#print axioms WZW.TypeE8.form
#print axioms WZW.TypeE8.generates
#print axioms WZW.TypeE8.global_eq
#print axioms WZW.TypeE8.real_upper
#print axioms WZW.TypeE8.level_one
#print axioms WZW.TypeE8.eigenvalues
#print axioms WZW.TypeE8.adjoint_two
#print axioms WZW.TypeE8.level_two
#print axioms WZW.TypeE8.freq_eq
#print axioms WZW.TypeE8.preserves
#print axioms WZW.TypeE8.Preserves.exponents
#print axioms WZW.TypeE8.fields
#print axioms WZW.TypeE8.three_matches
#print axioms WZW.TypeE8.five_matches
#print axioms WZW.TypeE8.level_three
#print axioms WZW.TypeE8.level_five_sup
#print axioms WZW.TypeE8.generator_field
#print axioms WZW.TypeE8.level_five

-- Type E₇ at every positive level.
#print axioms WZW.CyclotomicReduction.specialize
#print axioms WZW.CyclotomicReduction.square
#print axioms WZW.TypeE7.form
#print axioms WZW.TypeE7.real_upper
#print axioms WZW.TypeE7.vector_dimension
#print axioms WZW.TypeE7.vector_qdim
#print axioms WZW.TypeE7.generates
#print axioms WZW.TypeE7.global_large
#print axioms WZW.TypeE7.vector_pairs
#print axioms WZW.TypeE7.residue
#print axioms WZW.TypeE7.global_field
#print axioms WZW.TypeE7.fields
#print axioms WZW.TypeE7.vector_one
#print axioms WZW.TypeE7.vector_two
#print axioms WZW.TypeE7.vector_three
#print axioms WZW.TypeE7.level_three
#print axioms WZW.TypeE7.two_matches
#print axioms WZW.TypeE7.three_verlinde
#print axioms WZW.TypeE7.three_gap
#print axioms WZW.TypeE7.level_two
#print axioms WZW.TypeE7.level_one

-- Figures 1 and 2. Global field and degree table for every type and positive level.
#print axioms WZW.cyclotomic_degree
#print axioms WZW.subfield_degree
#print axioms WZW.real_degree
#print axioms WZW.totient_bound
#print axioms WZW.bound_of_small_totient
#print axioms WZW.smallDegree_eq
#print axioms WZW.degree_sixty
#print axioms WZW.sqrt_degree
#print axioms WZW.TypeF.degree_four
#print axioms WZW.TypeE8.degree_five
#print axioms WZW.GlobalEntry.small_eq
#print axioms WZW.global_table
#print axioms WZW.small_table

-- Proposition 5.7. Cyclic quotients and the prime-power exclusion.
#print axioms WZW.exponent_le
#print axioms WZW.real_abelian
#print axioms WZW.real_card
#print axioms WZW.real_prime_cyclic
#print axioms WZW.real_mono
#print axioms WZW.real_exponent_divisor
#print axioms WZW.exponent_arithmetic
#print axioms WZW.real_exponent_ne
#print axioms WZW.GlobalEntry.exponent_ne
#print axioms WZW.exponent_ne

-- Proposition 4.3. Intermediate fields, adjoint supports and type A.
#print axioms WZW.NoMiddle.of_square
#print axioms WZW.NoMiddle.double
#print axioms WZW.no_middle
#print axioms WZW.Weight.labelField_eq
#print axioms WZW.Weight.labelField_of_rational
#print axioms WZW.FusionClosed.adjoint
#print axioms WZW.common_diagonal
#print axioms WZW.Generating.symmetry
#print axioms WZW.dimension_closed
#print axioms WZW.square_of_diagonal
#print axioms WZW.Weight.label_trichotomy
#print axioms WZW.TypeA.rotate_mult
#print axioms WZW.TypeA.corner
#print axioms WZW.TypeA.adjoint
#print axioms WZW.TypeA.label_trichotomy

-- Lemma 4.2 and Proposition 4.3 in type C.
#print axioms WZW.ShortOrbit.action
#print axioms WZW.ShortOrbit.shift
#print axioms WZW.ShortOrbit.diagonal
#print axioms WZW.TypeC.pair_orbit
#print axioms WZW.TypeC.short_diagonal
#print axioms WZW.TypeC.vector_of_neighbor
#print axioms WZW.TypeC.flip_mult
#print axioms WZW.TypeC.adjoint
#print axioms WZW.TypeC.label_trichotomy

-- Lemma 4.2 and Proposition 4.3 in type E₈.
#print axioms WZW.FusionWalk.moment
#print axioms WZW.FusionWalk.obstruction
#print axioms WZW.FusionWalk.force
#print axioms WZW.SimpleGraph.field
#print axioms WZW.TypeE8.Level3.entries
#print axioms WZW.TypeE8.Level3.force
#print axioms WZW.TypeE8.Level4.entries
#print axioms WZW.TypeE8.Level4.force
#print axioms WZW.TypeE8.high
#print axioms WZW.TypeE8.simple_graph
#print axioms WZW.TypeE8.labels

-- Lemma 4.2 and Proposition 4.3 for G₂.
#print axioms WZW.OrbitRow.Test.square
#print axioms WZW.TypeG.long_test
#print axioms WZW.TypeG.square
#print axioms WZW.TypeG.simple_graph

-- Lemma 4.2 and Proposition 4.3 for F₄.
#print axioms WZW.TypeF.long_test
#print axioms WZW.TypeF.square
#print axioms WZW.TypeF.simple_graph

-- Lemma 4.2 and Proposition 4.3 for E₆.
#print axioms WZW.AlcoveGraph.branch
#print axioms WZW.AdjointOrbit.diagonal
#print axioms WZW.TypeE6.moves
#print axioms WZW.TypeE6.root_system
#print axioms WZW.TypeE6.wall_counts
#print axioms WZW.TypeE6.adjoint
#print axioms WZW.TypeE6.label_trichotomy

-- Lemma 4.2 and Proposition 4.3 for E₇.
#print axioms WZW.TypeE7.moves
#print axioms WZW.TypeE7.root_system
#print axioms WZW.TypeE7.wall_counts
#print axioms WZW.TypeE7.adjoint
#print axioms WZW.TypeE7.label_trichotomy

-- Lemma 4.2 and Proposition 4.3 in all types.
#print axioms WZW.Corner.qdim
#print axioms WZW.Corner.selection
#print axioms WZW.VectorSector.with_loop
#print axioms WZW.VectorSector.with_sign
#print axioms WZW.vector_branch
#print axioms WZW.DoubleRow.series
#print axioms WZW.DoubleRow.compare
#print axioms WZW.TypeB.phase_vector
#print axioms WZW.TypeB.branch
#print axioms WZW.TypeB.positive_double
#print axioms WZW.TypeB.negative_double
#print axioms WZW.TypeB.compare_square
#print axioms WZW.TypeB.constituent
#print axioms WZW.TypeB.adjoint
#print axioms WZW.TypeB.label_trichotomy
#print axioms WZW.TypeD.phase_vector
#print axioms WZW.TypeD.branch
#print axioms WZW.TypeD.positive_double
#print axioms WZW.TypeD.negative_double
#print axioms WZW.TypeD.compare_square
#print axioms WZW.TypeD.constituent
#print axioms WZW.TypeD.adjoint
#print axioms WZW.TypeD.label_trichotomy
#print axioms WZW.adjoint_support
#print axioms WZW.label_trichotomy
#print axioms WZW.mult_labels
#print axioms WZW.labels_closed
#print axioms WZW.adjoint_le

-- Example 4.4 and equation (28), including the braidings and all six label fields.
#print axioms Fibonacci.golden_numbering
#print axioms Fibonacci.Split.by_twist
#print axioms Fibonacci.Split.same_twist
#print axioms WZW.ScaledForm.casimir
#print axioms WZW.TypeE7.two_cases
#print axioms WZW.TypeC.Four.vector_rule
#print axioms WZW.TypeC.Four.qdim
#print axioms WZW.TypeC.Four.twist
#print axioms WZW.TypeE7.Two.zero
#print axioms WZW.TypeE7.Two.five
#print axioms WZW.TypeE7.Two.vector_rule
#print axioms WZW.TypeE7.Two.qdim
#print axioms WZW.TypeE7.Two.individual
#print axioms WZW.TypeE7.Two.twist
#print axioms WZW.TypeE7.Two.fp
#print axioms WZW.TypeE7.Two.phase
#print axioms WZW.TypeE7.Two.sub_fp
#print axioms WZW.TypeE7.Two.locate
#print axioms WZW.TypeE7.Two.adjoint
#print axioms WZW.TypeE7.Two.primitive
#print axioms WZW.TypeE7.Two.fermionic
#print axioms WZW.TypeE7.Two.of_weights
#print axioms WZW.TypeE7.Two.symplectic_spin
#print axioms WZW.TypeE7.Two.spin_phases
#print axioms WZW.TypeE7.Two.low
#print axioms WZW.TypeE7.Two.small_labels
#print axioms WZW.TypeE7.Two.ising
#print axioms WZW.TypeE7.Two.total
#print axioms WZW.TypeE7.Two.factorization
