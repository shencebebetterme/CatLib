/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 00:35:43 +08:00
-/
module

public import CatLib.FusionCategory.ModularExtension.Minimal.UnitaryCount
public import CatLib.FusionCategory.ModularExtension.Minimal.UnitaryGroup
public import CatLib.FusionCategory.ModularExtension.Minimal.SVecGroup
public import CatLib.FusionCategory.ModularExtension.Minimal.Kinds

public import CatLib.FusionCategory.Fermionic.Duality
public import CatLib.FusionCategory.Fermionic.Fiber
public import CatLib.FusionCategory.Fermionic.SplitDetection
public import CatLib.FusionCategory.Unitarity.Deligne
public import CatLib.FusionCategory.Unitarity.Boson
public import CatLib.FusionCategory.Fermionic.HilbertExtension
public import CatLib.FusionCategory.Fermionic.PseudoUnitary
public import CatLib.FusionCategory.Fermionic.UnitaryGluing
public import CatLib.FusionCategory.Fermionic.EvenClosures
public import CatLib.FusionCategory.Fermionic.LevelTwo
public import CatLib.FusionCategory.Fermionic.SplitClosures
public import CatLib.FusionCategory.Fermionic.ThetaCounterexample
public import CatLib.FusionCategory.Fermionic.ThetaObstruction
public import CatLib.FusionCategory.Fermionic.Zesting.Phase
public import CatLib.FusionCategory.Fermionic.Zesting.Total
public import CatLib.FusionCategory.Fermionic.Zesting.Closure
public import CatLib.FusionCategory.Fermionic.Zesting.Marked
public import CatLib.FusionCategory.Fermionic.Zesting.Action
public import CatLib.FusionCategory.Fermionic.Zesting.Classification

/-! # Bruillard et al., Fermionic Modular Categories and the 16-fold Way -/

open CatLib

-- §2. Fermion translation and the unconfined sector.
#check IsFermion
#check IsFermion.invertible
#check IsFermion.ne_unit
#check ModularHeight.fermion_twist
#check Fermionic.Sector
#check Fermionic.Sector.flip
#check Fermionic.Sector.twice
#check Fermionic.Sector.free
#check Fermionic.Sector.vacuum
#check Fermionic.Sector.twist
#check Fermionic.Sector.twist_sq
#check Fermionic.Sector.dual_ne_flip
#check Fermionic.Sector.dimension
#check Fermionic.Sector.translate
#check Fermionic.Sector.Label
#check Fermionic.Sector.labels
#check Fermionic.Sector.coeff
#check Fermionic.Sector.change_lifts

-- Theorem 2.6, directly for a slightly degenerate positive ribbon category.
#check Fermionic.weighted
#check Fermionic.gram
#check Fermionic.Sector.orthogonal
#check Fermionic.Sector.scale_sq
#check Fermionic.Sector.reduced_rows
#check Fermionic.Sector.normalized
#check Fermionic.Sector.unitary
#check Fermionic.Sector.sum_all
#check Fermionic.Sector.verlinde

-- Theorem 3.5 and Corollary 3.6.
#check Fermionic.oddLine
#check Fermionic.ofSuperCenter
#check Fermionic.exists_sector
#check Fermionic.Sector.blocks
#check Fermionic.Sector.twists
#check Fermionic.Sector.invertible
#check Fermionic.Sector.odd_gauss
#check Fermionic.Sector.inverse_gauss

-- §§3.4–3.5. Theorem 3.13.
#check SuperWitt.IsMinimalExtension
#check SuperWitt.isMinimalExtension_iff
#check Fermionic.Extends
#check IsFermion.tensor_square
#check IsFermion.boson
#check Witt.Product.ne_unit_of_fermions
#check BosonAlgebra.connectedEtale
#check LocalModules.freeOnFullyFaithfulOfFinrank
#check Fermionic.diagonal_finrank
#check Fermionic.diagonal
#check Fermionic.Extends.shift
#check Fermionic.shift_charge
#check Fermionic.charge_injective
#check Fermionic.generator
#check Fermionic.period
#check Fermionic.representatives
#check Fermionic.distinct
#check Fermionic.Extends.rotate
#check Fermionic.Extends.sixteen
#check Fermionic.exists_extension
#check Fermionic.sixteen

-- Theorem 3.14. Compare arbitrary minimal extensions by their common diagonal.
#check Fermionic.Extends.baseChange
#check Fermionic.diagonal_algebra
#check Fermionic.diagonal_image
#check Fermionic.block_sum
#check Fermionic.block_connected
#check Fermionic.block_central
#check Fermionic.compare_extensions
#check Fermionic.Extends.difference
#check Fermionic.off_lines
#check Fermionic.charge_bound
#check Fermionic.four_class
#check Fermionic.Extends.spectrum
#check Fermionic.Extends.equiv
#check Fermionic.Extends.card
#check Fermionic.realizedEquiv
#check Fermionic.card_realized

-- Theorem 3.1. The split criterion.
#check Fermionic.Split
#check Fermionic.Half
#check Fermionic.split_iff_half
#check Fermionic.complement
#check Fermionic.Four
#check Fermionic.centralizes_sVec
#check Fermionic.restrict
#check Fermionic.half_iff_four
#check Fermionic.split_criterion

-- Intrinsic formulations over algebraically closed fields of characteristic zero.
#check Fermionic.split_of_pointed
#check Fermionic.split_iff_join_center
#check Fermionic.split_iff_complement

-- Further consequences over ℂ in the absence of nontrivial Tannakian subcategories.
#check Fermionic.split_piece_iff
#check Fermionic.split_subcategory_iff
#check Fermionic.split_iff_factors
#check Fermionic.greatest_split
#check Fermionic.four_iff_factors

-- Unitary Deligne products for Theorem 3.13.
#check DaggerFrame.matrix_dagger
#check DaggerFrame.matrix_injective
#check DaggerFrame.realize_dagger
#check DaggerFrame.cstar
#check DaggerFrame.tensor
#check DaggerFrame.matrixFrame
#check DaggerFrame.ofFusion
#check DeligneTensorProduct.unitaryProduct

-- Theorems 3.13 and 3.14 with unitary modular targets and unitary braided inclusions.
#check CStarCategory.binary_normalization
#check UnitaryMultiplication.test
#check UnitaryMultiplication.normalized
#check UnitaryMultiplication.order_two
#check BosonAlgebra.normalized
#check BosonAlgebra.normalized_etale
#check Fermionic.diagonal_with
#check Witt.HasUnitary
#check Witt.HasUnitary.tensor
#check Witt.unitary_model
#check GradedHilbert.UnitaryModel.deligneProduct
#check LocalModules.unitaryModel
#check Fermionic.Extends.unitary_target
#check Fermionic.unitary_condensation
#check FusionImage.globalDim_of_index_two
#check SuperWitt.IsMinimalExtension.globalDim_eq
#check Fermionic.Extends.globalDim_eq
#check Fermionic.Extends.pseudoUnitary_iff
#check Fermionic.Extends.unitaryModel_iff
#check SuperWitt.baseChange_eq_classOf_iff_unitarizable
#check Fermionic.Extends.unitary_shift
#check Fermionic.UnitaryExtends
#check Fermionic.unitary_inclusion
#check Fermionic.unitary_iff
#check Fermionic.UnitaryExtends.shift
#check Fermionic.ising_comparison
#check Fermionic.unitary_generator
#check Fermionic.UnitaryExtends.rotate
#check Fermionic.UnitaryExtends.sixteen
#check Fermionic.UnitaryExtends.spectrum
#check Fermionic.UnitaryExtends.equiv
#check Fermionic.UnitaryExtends.card

-- Theorem 3.16.
#check ClosedSimpleClasses.unitaryFusionCategory
#check Fermionic.Extends.unitary_base
#check SlTwo.SU2.even_half
#check SlTwo.SU2.slight_even
#check SlTwo.SU2.ambient
#check SlTwo.SU2.ambient_extends
#check SlTwo.SU2.even_sixteen

-- Proposition 3.11 and Theorem 3.16 at m = 0.
#check Fermionic.off_lines_all
#check Fermionic.klein_form
#check Fermionic.klein_presentation
#check Fermionic.four_equivalence
#check Fermionic.RibbonEquivalent
#check Fermionic.RibbonEquivalent.unitary
#check Fermionic.ribbon_iff
#check Fermionic.sVec_of_two
#check Fermionic.Extends.phase
#check Fermionic.Sixteen
#check Fermionic.Extends.ribbon_iff_class
#check Fermionic.ribbon_sixteen
#check Fermionic.UnitaryExtends.exhausts

-- Unitary closures over any unitary base, without an initial extension.
#check SuperCenter.exists_unitaryMinimalExtension
#check Fermionic.exists_unitary_extension
#check Fermionic.unitary_sixteen
#check Fermionic.unitary_iff_baseChange
#check Fermionic.card_unitary
#check Fermionic.unitary_representative
#check Fermionic.Extends.unitaryModel
#check Fermionic.Extends.pseudoUnitary
#check Fermionic.unitary_two
#check Fermionic.UnitaryExtends.two
#check Fermionic.level_two
#check Fermionic.sVec_sixteen

-- Corollary 3.12.
#check Fermionic.half_equivalence
#check Fermionic.reflect_fermion
#check Fermionic.Extends.factor
#check Fermionic.product_closure
#check Fermionic.split_equivalence
#check Fermionic.split_products
#check Fermionic.split_sixteen

-- Theorem 2.7 and the counterexample to its final clause.
#check ThetaGroup.exists_hom
#check Fermionic.Sector.charge
#check Fermionic.Sector.fourth
#check Fermionic.Sector.commute
#check Fermionic.Sector.theta
#check ThetaGroup.parity
#check Fermionic.Sector.normalized_real
#check Fermionic.Sector.extends_psl
#check Fermionic.binary_twists
#check Fermionic.binary_square
#check Fermionic.inclusion_data
#check Fermionic.theta_counterexample

-- Necessary condition for projective extension.
#check Fermionic.Sector.self_dual_of_psl

-- Equation (3.3), the sign obstruction and the repaired coherence laws.
#check Fermionic.Zest.tensor
#check Fermionic.Zest.assoc
#check Fermionic.Zest.crossing
#check Fermionic.Zest.pentagon
#check Fermionic.Zest.forward
#check Fermionic.Zest.reverse
#check Fermionic.Zest.parity
#check Fermionic.Zest.exists_odd
#check Fermionic.Zest.phase_sq
#check Fermionic.Zest.corrected_sq
#check Fermionic.Zest.phase_relation
#check Fermionic.Zest.change_crossing
#check Fermionic.Zest.ReverseOdd
#check Fermionic.Zest.repaired
#check Fermionic.Zest.fail_printed
#check Fermionic.Zest.sign_obstruction

-- Theorem 3.15, construction of the braided fusion category.
#check Fermionic.Zest.Piece.off
#check Fermionic.Zest.Piece.pent
#check Fermionic.Zest.Piece.monoidal
#check Fermionic.Zest.Piece.braided
#check Fermionic.Zest.Piece.linear
#check Fermionic.Zest.Piece.support
#check Fermionic.Zest.Piece.cover
#check Fermionic.Zest.Piece.system
#check Fermionic.Zest.fusion
#check Fermionic.Zest.braided
#check Fermionic.Zest.labels
#check Fermionic.Zest.repIso

-- Corrected Theorem 3.15(i)–(ii), including the given unitary marking and equation (3.4).
#check Fermionic.Zest.Piece.pair_dagger
#check Fermionic.Zest.Piece.unitary_assoc
#check Fermionic.Zest.unitaryFusion
#check Fermionic.Zest.unitaryBraided
#check Fermionic.Zest.even_centralizes
#check Fermionic.Zest.nondegenerate
#check Fermionic.Zest.embedding
#check Fermionic.Zest.minimal
#check Fermionic.Zest.global
#check Fermionic.Zest.globalDim_eq
#check Fermionic.Zest.pseudoUnitary_iff
#check Fermionic.Zest.pseudoUnitary
#check Fermionic.Zest.fp
#check Fermionic.Zest.trace
#check Fermionic.Zest.trace_line
#check Fermionic.Zest.intertwine
#check Fermionic.Zest.s_matrix
#check Fermionic.Zest.t_matrix
#check Fermionic.Zest.gauss
#check Fermionic.Zest.charge
#check Fermionic.Zest.distinct
#check Fermionic.Zest.unitaryMarking
#check Fermionic.Zest.closure

-- Theorem 3.15(iii), independence of the marked representative and eight distinct iterates.
#check TensorGenerators.Comparison.braided
#check LinearBraidedEmbedding.Over.symm
#check LinearBraidedEmbedding.Over.trans
#check LinearBraidedEmbedding.Over.generators
#check Fermionic.Zest.lift_assoc
#check Fermionic.Zest.lift_crossing
#check Fermionic.Zest.pushBraided
#check Fermionic.Zest.comparisonMarking
#check Fermionic.Zest.respects_marking
#check Fermionic.Zest.Marked.zest
#check Fermionic.Zest.Marked.zest_cls
#check Fermionic.Zest.Marked.invariant_iterate
#check Fermionic.Zest.Marked.eight_distinct

-- Corrected Theorem 3.15(iii), comparison over the base and free action of Z/8.
#check Fermionic.Zest.Scalar.comp
#check Fermionic.Zest.Marked.Shift.comp
#check Fermionic.Zest.Marked.Shift.trivial
#check Fermionic.Zest.contract_left
#check Fermionic.Zest.contract_right
#check Fermionic.Zest.Plain.cancel_braid
#check Fermionic.Zest.Plain.cancel_assoc
#check Fermionic.Zest.Plain.twiceScalar
#check Fermionic.Zest.Marked.two_shift
#check Fermionic.Zest.Marked.four_iterates
#check Fermionic.Zest.Marked.periodic
#check Fermionic.Zest.Marked.action
#check Fermionic.Zest.Marked.generator
#check Fermionic.Zest.Marked.free

-- The eight-step zesting action is the even subgroup of the sixteen-fold way.
#check Fermionic.Zest.Marked.classesEquiv
#check Fermionic.Zest.Marked.card
#check Fermionic.Zest.Marked.charge_shift_iff
#check Fermionic.Zest.Marked.invariant_injective
#check Fermionic.Zest.Marked.forget_zest
#check Fermionic.Zest.Marked.forget_action
#check Fermionic.Zest.Marked.even_injective
#check Fermionic.Zest.Marked.orbit_iff

-- Equivalences preserve the ribbon and the unitary comparison over the base.
#check Fermionic.UnitaryClosure.equivalent_iff
#check Fermionic.UnitaryClosure.equivalent_iff_witt
#check Fermionic.UnitaryClosure.classesEquiv
#check Fermionic.UnitaryClosure.card
#check Fermionic.UnitaryClosure.markedEquiv
#check Fermionic.UnitaryClosure.card_marked
#check Fermionic.UnitaryClosure.card_zesting_orbits

-- Relative products realize addition over sVec and translation over the base.
#check Fermionic.Extension.relativeProduct_iff
#check Fermionic.Extension.isingIndex
#check Fermionic.Extension.glue_eq_iff
#check Fermionic.Extension.add_eq_iff
#check Fermionic.Extension.glue_assoc
#check Fermionic.Extension.glueEquiv
#check Fermionic.Extension.glue_iff_difference
#check Fermionic.Zest.Marked.relativeProduct_step
#check Fermionic.UnitaryClosure.glueEquiv_eq_iff
#check Fermionic.UnitaryClosure.exists_relativeProduct

#check CatLib.TensorCategory.MinimalExtension.cyclicEquiv

-- The unitary target of a marked extension can be recovered precisely
-- when its underlying fusion category admits a Hilbert model.
#check TensorCategory.IsMinimalExtension.exists_modularExtension_iff
#check TensorCategory.MinimalMext.precompEquiv
#check TensorCategory.Mext.precompEquiv
#check TensorCategory.Mext.forget_precomp
#check TensorCategory.Mext.existsUnique_iff
#check TensorCategory.Mext.unitarizableEquiv

-- With slight degeneracy this becomes a condition on the base alone.
-- The base need not be supplied with a chosen dagger or twist.
#check TensorCategory.IsMinimalExtension.unitaryModel_iff
#check TensorCategory.MinimalMext.isUnitarizable_iff
#check TensorCategory.Mext.nonempty_iff
#check TensorCategory.Mext.forget_bijective_iff
#check TensorCategory.Mext.forgetEquivOfModel
#check Fermionic.Zest.Marked.mextEquiv
#check Fermionic.Zest.Marked.forget_mextEquiv
#check Fermionic.Zest.Marked.nonempty_iff
#check Fermionic.Zest.Marked.forget_bijective_iff

-- A chosen pair of unitary extensions determines its unique translation.
#check TensorCategory.Mext.relativeAction
#check TensorCategory.Mext.exists_product_overSVec
#check TensorCategory.Mext.smul_eq_iff
#check TensorCategory.Mext.existsUnique_smul_eq
#check TensorCategory.Mext.orbit_eq

-- The two families and the count for a unitary slightly degenerate base.
#check CatLib.TensorCategory.MinimalExtension.kindEquiv
#check CatLib.TensorCategory.MinimalExtension.mk_eq_kindEquiv_inl_iff
#check CatLib.TensorCategory.MinimalExtension.mk_eq_kindEquiv_inr_iff
#check CatLib.TensorCategory.MinimalExtension.card_kinds
#check CatLib.TensorCategory.Mext.equivMinimal
#check CatLib.TensorCategory.card_mext_eq_sixteen_of_isSlightlyDegenerate
#check CatLib.TensorCategory.card_mext_eq_sixteen
