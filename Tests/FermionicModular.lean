/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-19 00:35:44 +08:00
-/
module

import CatLib.FusionCategory.ModularExtension.Minimal.UnitaryGroup
import CatLib.FusionCategory.ModularExtension.Minimal.Kinds
import CatLib.FusionCategory.Fermionic.Duality
import CatLib.FusionCategory.Fermionic.Fiber
import CatLib.FusionCategory.Fermionic.SplitDetection
import CatLib.FusionCategory.Unitarity.Deligne
import CatLib.FusionCategory.Unitarity.Boson
import CatLib.FusionCategory.Fermionic.HilbertExtension
import CatLib.FusionCategory.Fermionic.PseudoUnitary
import CatLib.FusionCategory.Fermionic.UnitaryGluing
import CatLib.FusionCategory.Fermionic.EvenClosures
import CatLib.FusionCategory.Fermionic.LevelTwo
import CatLib.FusionCategory.Fermionic.SplitClosures
import CatLib.FusionCategory.Fermionic.ThetaCounterexample
import CatLib.FusionCategory.Fermionic.ThetaObstruction
import CatLib.FusionCategory.Fermionic.Zesting.Phase
import CatLib.FusionCategory.Fermionic.Zesting.Total
import CatLib.FusionCategory.Fermionic.Zesting.Closure
import CatLib.FusionCategory.Fermionic.Zesting.Action

/-! # Bruillard et al., Fermionic Modular Categories and the 16-fold Way -/

open CatLib

-- §2. Fermion translation and the unconfined sector.
#print axioms IsFermion
#print axioms IsFermion.invertible
#print axioms IsFermion.ne_unit
#print axioms ModularHeight.fermion_twist
#print axioms Fermionic.Sector
#print axioms Fermionic.Sector.flip
#print axioms Fermionic.Sector.twice
#print axioms Fermionic.Sector.free
#print axioms Fermionic.Sector.vacuum
#print axioms Fermionic.Sector.twist
#print axioms Fermionic.Sector.twist_sq
#print axioms Fermionic.Sector.dual_ne_flip
#print axioms Fermionic.Sector.dimension
#print axioms Fermionic.Sector.translate
#print axioms Fermionic.Sector.Label
#print axioms Fermionic.Sector.labels
#print axioms Fermionic.Sector.coeff
#print axioms Fermionic.Sector.change_lifts

-- Theorem 2.6, directly for a slightly degenerate positive ribbon category.
#print axioms Fermionic.weighted
#print axioms Fermionic.gram
#print axioms Fermionic.Sector.orthogonal
#print axioms Fermionic.Sector.scale_sq
#print axioms Fermionic.Sector.reduced_rows
#print axioms Fermionic.Sector.normalized
#print axioms Fermionic.Sector.unitary
#print axioms Fermionic.Sector.sum_all
#print axioms Fermionic.Sector.verlinde

-- Theorem 3.5 and Corollary 3.6.
#print axioms Fermionic.oddLine
#print axioms Fermionic.ofSuperCenter
#print axioms Fermionic.exists_sector
#print axioms Fermionic.Sector.blocks
#print axioms Fermionic.Sector.twists
#print axioms Fermionic.Sector.invertible
#print axioms Fermionic.Sector.odd_gauss
#print axioms Fermionic.Sector.inverse_gauss

-- §§3.4–3.5. Theorem 3.13.
#print axioms SuperWitt.IsMinimalExtension
#print axioms SuperWitt.isMinimalExtension_iff
#print axioms Fermionic.Extends
#print axioms IsFermion.tensor_square
#print axioms IsFermion.boson
#print axioms Witt.Product.ne_unit_of_fermions
#print axioms BosonAlgebra.connectedEtale
#print axioms LocalModules.freeOnFullyFaithfulOfFinrank
#print axioms Fermionic.diagonal_finrank
#print axioms Fermionic.diagonal
#print axioms Fermionic.Extends.shift
#print axioms Fermionic.shift_charge
#print axioms Fermionic.charge_injective
#print axioms Fermionic.generator
#print axioms Fermionic.period
#print axioms Fermionic.representatives
#print axioms Fermionic.distinct
#print axioms Fermionic.Extends.rotate
#print axioms Fermionic.Extends.sixteen
#print axioms Fermionic.exists_extension
#print axioms Fermionic.sixteen

-- Theorem 3.14. Compare arbitrary minimal extensions by their common diagonal.
#print axioms Fermionic.Extends.baseChange
#print axioms Fermionic.diagonal_algebra
#print axioms Fermionic.diagonal_image
#print axioms Fermionic.block_sum
#print axioms Fermionic.block_connected
#print axioms Fermionic.block_central
#print axioms Fermionic.compare_extensions
#print axioms Fermionic.Extends.difference
#print axioms Fermionic.off_lines
#print axioms Fermionic.charge_bound
#print axioms Fermionic.four_class
#print axioms Fermionic.Extends.spectrum
#print axioms Fermionic.Extends.equiv
#print axioms Fermionic.Extends.card
#print axioms Fermionic.realizedEquiv
#print axioms Fermionic.card_realized

-- Theorem 3.1. The split criterion.
#print axioms Fermionic.Split
#print axioms Fermionic.Half
#print axioms Fermionic.split_iff_half
#print axioms Fermionic.complement
#print axioms Fermionic.Four
#print axioms Fermionic.centralizes_sVec
#print axioms Fermionic.restrict
#print axioms Fermionic.half_iff_four
#print axioms Fermionic.split_criterion

-- Intrinsic formulations over algebraically closed fields of characteristic zero.
#print axioms Fermionic.split_of_pointed
#print axioms Fermionic.split_iff_join_center
#print axioms Fermionic.split_iff_complement

-- Further consequences over ℂ in the absence of nontrivial Tannakian subcategories.
#print axioms Fermionic.split_piece_iff
#print axioms Fermionic.split_subcategory_iff
#print axioms Fermionic.split_iff_factors
#print axioms Fermionic.greatest_split
#print axioms Fermionic.four_iff_factors

-- Unitary Deligne products for Theorem 3.13.
#print axioms DaggerFrame.matrix_dagger
#print axioms DaggerFrame.matrix_injective
#print axioms DaggerFrame.realize_dagger
#print axioms DaggerFrame.cstar
#print axioms DaggerFrame.tensor
#print axioms DaggerFrame.matrixFrame
#print axioms DaggerFrame.ofFusion
#print axioms DeligneTensorProduct.unitaryProduct

-- Theorems 3.13 and 3.14 with unitary modular targets and unitary braided inclusions.
#print axioms CStarCategory.binary_normalization
#print axioms UnitaryMultiplication.test
#print axioms UnitaryMultiplication.normalized
#print axioms UnitaryMultiplication.order_two
#print axioms BosonAlgebra.normalized
#print axioms BosonAlgebra.normalized_etale
#print axioms Fermionic.diagonal_with
#print axioms Witt.HasUnitary
#print axioms Witt.HasUnitary.tensor
#print axioms Witt.unitary_model
#print axioms GradedHilbert.UnitaryModel.deligneProduct
#print axioms LocalModules.unitaryModel
#print axioms Fermionic.Extends.unitary_target
#print axioms Fermionic.unitary_condensation
#print axioms FusionImage.globalDim_of_index_two
#print axioms SuperWitt.IsMinimalExtension.globalDim_eq
#print axioms Fermionic.Extends.globalDim_eq
#print axioms Fermionic.Extends.pseudoUnitary_iff
#print axioms Fermionic.Extends.unitaryModel_iff
#print axioms SuperWitt.baseChange_eq_classOf_iff_unitarizable
#print axioms Fermionic.Extends.unitary_shift
#print axioms Fermionic.UnitaryExtends
#print axioms Fermionic.unitary_inclusion
#print axioms Fermionic.unitary_iff
#print axioms Fermionic.UnitaryExtends.shift

-- The input categories require Hilbert presentations only on the base
-- and the translating factor. The output includes an actual dagger.
example {B : SuperWitt.Model ℂ} {X Y : Witt.Model ℂ}
    (h : Fermionic.Extends B X)
    (b : Nonempty (GradedHilbert.UnitaryModel B.C))
    (y : Nonempty (GradedHilbert.UnitaryModel Y.C))
    (f : Y.HasFermion) (d : fusionGlobalFPDim (C := Y.C) ℂ = 4) :
    ∃ U : Witt.Model ℂ, Witt.HasUnitary U ∧ Fermionic.Extends B U ∧
      Witt.classOf U = Witt.classOf X + Witt.classOf Y :=
  h.unitary_shift (h.unitaryModel_iff.mpr b) y f d

#print axioms Fermionic.ising_comparison
#print axioms Fermionic.unitary_generator
#print axioms Fermionic.UnitaryExtends.rotate
#print axioms Fermionic.UnitaryExtends.sixteen
#print axioms Fermionic.UnitaryExtends.spectrum
#print axioms Fermionic.UnitaryExtends.equiv
#print axioms Fermionic.UnitaryExtends.card

-- Theorem 3.16.
#print axioms ClosedSimpleClasses.unitaryFusionCategory
#print axioms Fermionic.Extends.unitary_base
#print axioms SlTwo.SU2.even_half
#print axioms SlTwo.SU2.slight_even
#print axioms SlTwo.SU2.ambient
#print axioms SlTwo.SU2.ambient_extends
#print axioms SlTwo.SU2.even_sixteen

-- Proposition 3.11 and Theorem 3.16 at m = 0.
#print axioms Fermionic.off_lines_all
#print axioms Fermionic.klein_form
#print axioms Fermionic.klein_presentation
#print axioms Fermionic.four_equivalence
#print axioms Fermionic.RibbonEquivalent
#print axioms Fermionic.RibbonEquivalent.unitary
#print axioms Fermionic.ribbon_iff
#print axioms Fermionic.sVec_of_two
#print axioms Fermionic.Extends.phase
#print axioms Fermionic.Sixteen
#print axioms Fermionic.UnitaryExtends.two
#print axioms Fermionic.level_two
#print axioms Fermionic.sVec_sixteen

-- Corollary 3.12.
#print axioms Fermionic.half_equivalence
#print axioms Fermionic.reflect_fermion
#print axioms Fermionic.Extends.factor
#print axioms Fermionic.product_closure
#print axioms Fermionic.split_equivalence
#print axioms Fermionic.split_products
#print axioms Fermionic.split_sixteen

-- Theorem 2.7 and the counterexample to its final clause.
#print axioms ThetaGroup.exists_hom
#print axioms Fermionic.Sector.charge
#print axioms Fermionic.Sector.fourth
#print axioms Fermionic.Sector.commute
#print axioms Fermionic.Sector.theta
#print axioms ThetaGroup.parity
#print axioms Fermionic.Sector.normalized_real
#print axioms Fermionic.Sector.extends_psl
#print axioms Fermionic.binary_twists
#print axioms Fermionic.binary_square
#print axioms Fermionic.inclusion_data
#print axioms Fermionic.theta_counterexample

-- Necessary condition for projective extension.
#print axioms Fermionic.Sector.self_dual_of_psl

-- Equation (3.3), the sign obstruction and the repaired coherence laws.
#print axioms Fermionic.Zest.tensor
#print axioms Fermionic.Zest.assoc
#print axioms Fermionic.Zest.crossing
#print axioms Fermionic.Zest.pentagon
#print axioms Fermionic.Zest.forward
#print axioms Fermionic.Zest.reverse
#print axioms Fermionic.Zest.parity
#print axioms Fermionic.Zest.exists_odd
#print axioms Fermionic.Zest.phase_sq
#print axioms Fermionic.Zest.corrected_sq
#print axioms Fermionic.Zest.phase_relation
#print axioms Fermionic.Zest.change_crossing
#print axioms Fermionic.Zest.ReverseOdd
#print axioms Fermionic.Zest.repaired
#print axioms Fermionic.Zest.fail_printed
#print axioms Fermionic.Zest.sign_obstruction

-- Theorem 3.15, construction of the braided fusion category.
#print axioms Fermionic.Zest.Piece.off
#print axioms Fermionic.Zest.Piece.pent
#print axioms Fermionic.Zest.Piece.monoidal
#print axioms Fermionic.Zest.Piece.braided
#print axioms Fermionic.Zest.Piece.linear
#print axioms Fermionic.Zest.Piece.support
#print axioms Fermionic.Zest.Piece.cover
#print axioms Fermionic.Zest.Piece.system
#print axioms Fermionic.Zest.fusion
#print axioms Fermionic.Zest.braided
#print axioms Fermionic.Zest.labels
#print axioms Fermionic.Zest.repIso

-- Corrected Theorem 3.15(i)–(ii), including the given unitary marking and equation (3.4).
#print axioms Fermionic.Zest.Piece.pair_dagger
#print axioms Fermionic.Zest.Piece.unitary_assoc
#print axioms Fermionic.Zest.unitaryFusion
#print axioms Fermionic.Zest.unitaryBraided
#print axioms Fermionic.Zest.even_centralizes
#print axioms Fermionic.Zest.nondegenerate
#print axioms Fermionic.Zest.embedding
#print axioms Fermionic.Zest.minimal
#print axioms Fermionic.Zest.global
#print axioms Fermionic.Zest.globalDim_eq
#print axioms Fermionic.Zest.pseudoUnitary_iff
#print axioms Fermionic.Zest.pseudoUnitary
#print axioms Fermionic.Zest.fp
#print axioms Fermionic.Zest.trace
#print axioms Fermionic.Zest.trace_line
#print axioms Fermionic.Zest.intertwine
#print axioms Fermionic.Zest.s_matrix
#print axioms Fermionic.Zest.t_matrix
#print axioms Fermionic.Zest.gauss
#print axioms Fermionic.Zest.charge
#print axioms Fermionic.Zest.distinct
#print axioms Fermionic.Zest.unitaryMarking
#print axioms Fermionic.Zest.closure

-- Theorem 3.15(iii), independence of the marked representative and eight distinct iterates.
#print axioms TensorGenerators.Comparison.braided
#print axioms LinearBraidedEmbedding.Over.symm
#print axioms LinearBraidedEmbedding.Over.trans
#print axioms LinearBraidedEmbedding.Over.generators
#print axioms Fermionic.Zest.lift_assoc
#print axioms Fermionic.Zest.lift_crossing
#print axioms Fermionic.Zest.pushBraided
#print axioms Fermionic.Zest.comparisonMarking
#print axioms Fermionic.Zest.respects_marking
#print axioms Fermionic.Zest.Marked.zest
#print axioms Fermionic.Zest.Marked.zest_cls
#print axioms Fermionic.Zest.Marked.invariant_iterate
#print axioms Fermionic.Zest.Marked.eight_distinct

-- Corrected Theorem 3.15(iii), comparison over the base and free action of Z/8.
#print axioms Fermionic.Zest.Scalar.comp
#print axioms Fermionic.Zest.Marked.Shift.comp
#print axioms Fermionic.Zest.Marked.Shift.trivial
#print axioms Fermionic.Zest.contract_left
#print axioms Fermionic.Zest.contract_right
#print axioms Fermionic.Zest.Plain.cancel_braid
#print axioms Fermionic.Zest.Plain.cancel_assoc
#print axioms Fermionic.Zest.Plain.twiceScalar
#print axioms Fermionic.Zest.Marked.two_shift
#print axioms Fermionic.Zest.Marked.four_iterates
#print axioms Fermionic.Zest.Marked.periodic
#print axioms Fermionic.Zest.Marked.action
#print axioms Fermionic.Zest.Marked.generator
#print axioms Fermionic.Zest.Marked.free

example (B : SuperWitt.Model ℂ) :
    Nat.card {c : WittGroup ℂ // ∃ Y, Fermionic.Extends B Y ∧ Witt.classOf Y = c} = 16 :=
  Fermionic.card_realized B

example (B : SuperWitt.Model ℂ) :
    ∃ U : Fin 16 → Witt.Model ℂ, (∀ i, Fermionic.Extends B (U i)) ∧
      Function.Injective (fun i => Witt.classOf (U i)) := Fermionic.sixteen B

section
open Fermionic.Extension
variable {B : SuperWitt.Model ℂ}

example : Nat.card (Classes B) = 16 := card B

example (M N : Fermionic.Extension B) :
    M.i.Over N.i ↔ Witt.classOf M.X = Witt.classOf N.X := over_iff M.minimal N.minimal

example (M : Fermionic.Extension B) (x : Classes B) :
    M.enumerate (x -ᵥ M.cls) = x := vsub_vadd x M.cls

example (x : Classes B) (m n : ZMod 16) :
    m +ᵥ x = n +ᵥ x ↔ m = n := (Equiv.vaddConst x).injective.eq_iff

example (x : Classes B) :
    witt ((1 : ZMod 16) +ᵥ x) = witt x + Witt.classOf Ising.model := by
  rw [witt_vadd, show (1 : ZMod 16).val = 1 by decide, one_smul]

#print axioms Fermionic.Extension.card
#print axioms Fermionic.Extension.over_iff
#print axioms Fermionic.Extension.fiberEquiv
#print axioms Fermionic.Extension.enumerate
#print axioms Fermionic.Extension.witt_vsub
end

example {B : SuperWitt.Model ℂ} {X Y : Witt.Model ℂ}
    (x : Fermionic.Extends B X) (y : Fermionic.Extends B Y) :
    Fermionic.RibbonEquivalent X Y ↔ Witt.classOf X = Witt.classOf Y :=
  x.ribbon_iff_class y

#print axioms Fermionic.Extends.ribbon_iff_class
#print axioms Fermionic.ribbon_sixteen
#print axioms Fermionic.UnitaryExtends.exhausts

-- Unitary closures over any unitary base, without an initial extension.
#print axioms SuperCenter.exists_unitaryMinimalExtension
#print axioms Fermionic.exists_unitary_extension
#print axioms Fermionic.unitary_sixteen
#print axioms Fermionic.unitary_iff_baseChange
#print axioms Fermionic.card_unitary
#print axioms Fermionic.unitary_representative
#print axioms Fermionic.Extends.unitaryModel
#print axioms Fermionic.Extends.pseudoUnitary
#print axioms Fermionic.unitary_two

section
open Fermionic.Zest.Marked
variable {B : SuperWitt.Model ℂ}

example (M : Fermionic.Zest.Marked B) : Nat.card (Classes B) = 16 := card M

example (x y : Classes B) : invariant x = invariant y ↔ x = y :=
  invariant_injective.eq_iff

example (x : Classes B) : forget (zest x) = (2 : ZMod 16) +ᵥ forget x := forget_zest x

example (x y : Classes B) :
    (∃ n : ZMod 8, n +ᵥ x = y) ↔ (forget y -ᵥ forget x : ZMod 16).val % 2 = 0 :=
  orbit_iff x y

#print axioms Fermionic.Zest.Marked.classesEquiv
#print axioms Fermionic.Zest.Marked.card
#print axioms Fermionic.Zest.Marked.charge_shift_iff
#print axioms Fermionic.Zest.Marked.invariant_injective
#print axioms Fermionic.Zest.Marked.forget_zest
#print axioms Fermionic.Zest.Marked.forget_action
#print axioms Fermionic.Zest.Marked.even_injective
#print axioms Fermionic.Zest.Marked.orbit_iff
end

-- Equivalences preserve the ribbon and the unitary comparison over the base.
#print axioms Fermionic.UnitaryClosure.equivalent_iff
#print axioms Fermionic.UnitaryClosure.equivalent_iff_witt
#print axioms Fermionic.UnitaryClosure.classesEquiv
#print axioms Fermionic.UnitaryClosure.card
#print axioms Fermionic.UnitaryClosure.markedEquiv
#print axioms Fermionic.UnitaryClosure.card_marked
#print axioms Fermionic.UnitaryClosure.card_zesting_orbits

section
open Fermionic
variable (B : SuperWitt.Model ℂ) [CStarCategory B.C] [UnitaryMonoidalCategory B.C]

example : Nat.card (UnitaryClosure.Classes B) = 16 := UnitaryClosure.card B

example : Nat.card (Zest.Marked.Orbits B) = 2 := UnitaryClosure.card_zesting_orbits B

example (M N : UnitaryClosure B) :
    M.cls = N.cls ↔ Witt.classOf M.X = Witt.classOf N.X :=
  UnitaryClosure.cls_eq_iff.trans (M.equivalent_iff_witt N)

end

-- Relative products realize addition over sVec and translation over the base.
#print axioms Fermionic.Extension.relativeProduct_iff
#print axioms Fermionic.Extension.isingIndex
#print axioms Fermionic.Extension.glue_eq_iff
#print axioms Fermionic.Extension.add_eq_iff
#print axioms Fermionic.Extension.glue_assoc
#print axioms Fermionic.Extension.glueEquiv
#print axioms Fermionic.Extension.glue_iff_difference
#print axioms Fermionic.Zest.Marked.relativeProduct_step
#print axioms Fermionic.UnitaryClosure.glueEquiv_eq_iff
#print axioms Fermionic.UnitaryClosure.exists_relativeProduct

section
open Fermionic
variable {B : SuperWitt.Model ℂ}

example (M Z : Extension B) (N : Extension (SuperWitt.sVec ℂ)) :
    Fermionic.Extension.RelativeProduct M N Z ↔
      Extension.isingIndex N.cls = Z.cls -ᵥ M.cls :=
  (Extension.glue_eq_iff M N Z).symm.trans (Extension.glue_iff_difference _ _ _)

example (M : Zest.Marked B) (N : Extension (SuperWitt.sVec ℂ))
    (h : Extension.isingIndex N.cls = 2) :
    Fermionic.Extension.RelativeProduct M.toExtension N M.step.toExtension :=
  M.relativeProduct_step N h

example [CStarCategory B.C] [UnitaryMonoidalCategory B.C]
    (M Z : UnitaryClosure B) :
    ∃! g, UnitaryClosure.glueEquiv M.cls g = Z.cls :=
  (UnitaryClosure.glueEquiv M.cls).bijective.existsUnique Z.cls

end

-- Minimal extension classes and their cyclic and Ising labels.
#print axioms CatLib.TensorCategory.MinimalExtension.cyclicEquiv

-- The unitary target of a marked extension can be recovered precisely
-- when its underlying fusion category admits a Hilbert model.
#print axioms TensorCategory.IsMinimalExtension.exists_modularExtension_iff
#print axioms TensorCategory.MinimalMext.precompEquiv
#print axioms TensorCategory.Mext.precompEquiv
#print axioms TensorCategory.Mext.forget_precomp
#print axioms TensorCategory.Mext.existsUnique_iff
#print axioms TensorCategory.Mext.unitarizableEquiv

-- With slight degeneracy this becomes a condition on the base alone.
-- The base need not be supplied with a chosen dagger or twist.
#print axioms TensorCategory.IsMinimalExtension.unitaryModel_iff
#print axioms TensorCategory.MinimalMext.isUnitarizable_iff
#print axioms TensorCategory.Mext.nonempty_iff
#print axioms TensorCategory.Mext.forget_bijective_iff
#print axioms TensorCategory.Mext.forgetEquivOfModel
#print axioms Fermionic.Zest.Marked.mextEquiv
#print axioms Fermionic.Zest.Marked.forget_mextEquiv
#print axioms Fermionic.Zest.Marked.nonempty_iff
#print axioms Fermionic.Zest.Marked.forget_bijective_iff

-- A chosen pair of unitary extensions determines its unique translation.
#print axioms TensorCategory.Mext.relativeAction
#print axioms TensorCategory.Mext.exists_product_overSVec
#print axioms TensorCategory.Mext.smul_eq_iff
#print axioms TensorCategory.Mext.existsUnique_smul_eq
#print axioms TensorCategory.Mext.orbit_eq

#print axioms CatLib.TensorCategory.MinimalExtension.kindEquiv
#print axioms CatLib.TensorCategory.MinimalExtension.mk_eq_kindEquiv_inl_iff
#print axioms CatLib.TensorCategory.MinimalExtension.mk_eq_kindEquiv_inr_iff
#print axioms CatLib.TensorCategory.MinimalExtension.card_kinds
#print axioms CatLib.TensorCategory.Mext.equivMinimal
#print axioms CatLib.TensorCategory.card_mext_eq_sixteen_of_isSlightlyDegenerate
#print axioms CatLib.TensorCategory.card_mext_eq_sixteen
