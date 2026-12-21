/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 08:28:18 +08:00
-/
module

import CatLib.CategoryTheory.Monoidal.Bimonad
import CatLib.CategoryTheory.Monoidal.Bimonad.LeftDescent
import CatLib.CategoryTheory.Monoidal.Bimonad.Augmentation.LaxCenter
import CatLib.CategoryTheory.Monoidal.Bimonad.Augmentation.RegularInverse
import CatLib.CategoryTheory.Monoidal.Bimonad.Augmentation.Restriction
import CatLib.CategoryTheory.Monoidal.Bimonad.Augmentation.HopfEquivalence
import CatLib.CategoryTheory.Monoidal.Bimonad.Augmentation.Representation
import CatLib.CategoryTheory.Monoidal.Bimonad.Induced.Representation
import CatLib.CategoryTheory.Monoidal.Bimonad.Induced.Comonoidal
import CatLib.CategoryTheory.Monoidal.Bimonad.Cotensor.Associativity
import CatLib.CategoryTheory.Monoidal.Bimonad.Cotensor.Monoidal
import CatLib.CategoryTheory.Monoidal.Bimonad.Cotensor.Recovery
import CatLib.CategoryTheory.Monoidal.Bimonad.Cotensor.Preservation
import CatLib.CategoryTheory.Monoidal.Bimonad.Induced.MonoidalComparison
import CatLib.CategoryTheory.Monoidal.Bimonad.Induced.RoundTrip
import CatLib.CategoryTheory.Monoidal.Bimonad.Cross.Monadic
import CatLib.CategoryTheory.Monoidal.Bimonad.Cross.BimonadInverse
import CatLib.CategoryTheory.Monoidal.Bimonad.Cross.HopfQuotient
import CatLib.CategoryTheory.Monoidal.Bimonad.Cross.Split
import CatLib.CategoryTheory.Monoidal.Bimonad.Fibre.Regular
import CatLib.CategoryTheory.Monoidal.Bimonad.Fibre.Coordinates
import CatLib.TensorCategory.HopfAlgebroid.Finite
import CatLib.TensorCategory.HopfAlgebroid.Modules
import CatLib.TensorCategory.HopfAlgebroid.Reconstruction
import CatLib.CategoryTheory.Monoidal.Bimonad.Balanced.Actions

/-! # Hopf monads on monoidal categories

Alain Bruguières, Steve Lack and Alexis Virelizier,
[arXiv:1003.1920v4](https://arxiv.org/abs/1003.1920v4).
-/

open CatLib CatLib.Bimonad CatLib.MonadAlgebras

-- Section 2. Fusion and Hopf operators.
#print axioms leftFusion
#print axioms rightFusion
#print axioms LeftFusionInvertible
#print axioms RightFusionInvertible
#print axioms Adjunction.left
#print axioms Adjunction.right
#print axioms Adjunction.fusion_left
#print axioms Adjunction.fusion_right
#print axioms Adjunction.left_at
#print axioms Adjunction.right_at
#print axioms Adjunction.hopf_iff
#print axioms Adjunction.preHopf_iff
#print axioms Adjunction.left_iff
#print axioms Adjunction.right_iff
#print axioms Adjunction.left_comp
#print axioms Adjunction.right_comp
#print axioms Adjunction.left_iso_comp
#print axioms Adjunction.right_iso_comp
#print axioms CarrierMap.inverse
#print axioms CarrierMap.iso
#print axioms isIso_of_free

-- Proposition 3.5. The induced maps on internal Homs are mates.
#print axioms Adjunction.leftComparison
#print axioms Adjunction.rightComparison
#print axioms Adjunction.left_mate
#print axioms Adjunction.right_mate
#print axioms Adjunction.left_hopf_iff
#print axioms Adjunction.right_hopf_iff

-- Theorem 3.6. Both the general criterion and chosen lifts.
#print axioms Adjunction.left_preserves_iff
#print axioms Adjunction.right_preserves_iff
#print axioms left_closed_iff
#print axioms right_closed_iff
#print axioms leftClosed
#print axioms rightClosed
#print axioms ParametricLifting.transpose
#print axioms ParametricLifting.BinaryAntipode
#print axioms left_comparison
#print axioms right_comparison
#print axioms left_binary_iff
#print axioms right_binary_iff
#print axioms ParametricLifting.antipode
#print axioms ParametricLifting.BinaryAntipode.invertible
#print axioms CarrierMap.Binary.inverse

-- Theorem 3.10.
#print axioms left_dual_of_operator
#print axioms right_dual_of_operator
#print axioms left_unary_iff
#print axioms right_unary_iff

-- Theorem 3.13 and Lemma 3.14.
#print axioms Lifting.functor
#print axioms Lifting.Paired
#print axioms Lifting.Paired.adjunction
#print axioms Lifting.Paired.cell_rev
#print axioms Lifting.Paired.rev_cell
#print axioms Lifting.Paired.unique
#print axioms Lifting.rightLift
#print axioms Lifting.paired_rightLift
#print axioms Lifting.lift_iff

-- Maschke, Theorem 6.11 and Remark 6.12, right side.
#print axioms rightPreHopf_iff
#print axioms maschke_pre
#print axioms RightModule.decomposition
#print axioms RightModule.ofIso
#print axioms RightModule.preserved_of_induce
#print axioms RightModule.fundamental_pre

-- Theorem 6.11, Remark 6.12 and the coinvariant quasi-inverses.
#print axioms cop_right
#print axioms cop_left
#print axioms leftPreHopf_iff
#print axioms RightModule.inclusion
#print axioms RightModule.inverse_limit
#print axioms LeftModule.ofCoaction
#print axioms LeftModule.counit
#print axioms LeftModule.coassoc
#print axioms LeftModule.free_coact
#print axioms LeftModule.fundamental_pre
#print axioms LeftModule.inclusion
#print axioms LeftModule.inverse_limit

-- Lemmas 5.15 and 5.16. Reconstructing the bialgebra on T(𝟙).
#print axioms Augmentation.u
#print axioms Augmentation.v
#print axioms Augmentation.regular
#print axioms Augmentation.regular_right
#print axioms Bimonad.Regular.comparison
#print axioms Bimonad.Regular.ext
#print axioms Bimonad.Regular.σ
#print axioms Bimonad.Regular.s_tensor
#print axioms Bimonad.Regular.mon
#print axioms Bimonad.Regular.m_cross
#print axioms Bimonad.Regular.comon
#print axioms Bimonad.Regular.s_diagonal
#print axioms Bimonad.Regular.m_diagonal
#print axioms Bimonad.Regular.reconstruct
#print axioms Bimonad.Regular.invertible
#print axioms Bimonad.Regular.normalForm
#print axioms Bimonad.Regular.u_mul
#print axioms Bimonad.Regular.u_tensor
#print axioms Bimonad.Regular.u_augmentation
#print axioms Bimonad.Regular.u_one

-- Lemmas 5.3 and 5.16, Theorem 5.17.
#print axioms Augmentation.inverse_formula
#print axioms LaxCentralCoalgebra.split
#print axioms LaxCentralCoalgebra.oplax
#print axioms LaxCentralBialgebra.bimonad
#print axioms LaxCentralBialgebra.augmentation
#print axioms LaxCentralBialgebra.u_f
#print axioms LaxCentralBialgebra.v_f
#print axioms LaxCentralBialgebra.regular
#print axioms Bimonad.Augmented.Hom.counit
#print axioms Bimonad.Augmented.Hom.u
#print axioms Bimonad.Augmented.Hom.v
#print axioms Bimonad.Augmented.central
#print axioms Bimonad.Augmented.monadIso
#print axioms Bimonad.Augmented.comparison
#print axioms Bimonad.Augmented.comparison_app
#print axioms CentralBialg.realization
#print axioms CentralBialg.atUnit
#print axioms CentralBialg.determined
#print axioms CentralBialg.atUnit_slide
#print axioms CentralBialg.atUnit_comul
#print axioms CentralBialg.recover
#print axioms CentralBialg.recover_map
#print axioms CentralBialg.image_iff
#print axioms CentralBialg.equivalence

-- Lemma 5.1(a), Proposition 5.4(a) and Corollary 5.18(a).
#print axioms Bimonad.Galois.fusion_iff
#print axioms Bimonad.Galois.left
#print axioms Bimonad.Galois.right
#print axioms Bimonad.LaxCentralBialgebra.antipode_cross
#print axioms Bimonad.CentralBialg.left_criterion
#print axioms Bimonad.Augmentation.left_pre_iff
#print axioms Bimonad.Augmentation.right_pre_iff
#print axioms Bimonad.CentralBialg.leftEquivalence

-- Lemma 5.1(b), Proposition 5.4(b), Theorem 5.7 and Corollary 5.18(b).
#print axioms Bimonad.LaxCentralBialgebra.opFusion_factor
#print axioms Bimonad.LaxCentralBialgebra.opFusion_iff
#print axioms Bimonad.LaxCentralBialgebra.right_factor
#print axioms Bimonad.LaxCentralBialgebra.crossing_of_pre
#print axioms Bimonad.CentralBialg.right_criterion
#print axioms Bimonad.LaxCentralBialgebra.inCenter
#print axioms Bimonad.LaxCentralBialgebra.Antipode.hopf
#print axioms Bimonad.LaxCentralBialgebra.Antipode.inverse
#print axioms Bimonad.LaxCentralBialgebra.Antipode.inverse_opposite
#print axioms Bimonad.CentralBialg.criterion
#print axioms Bimonad.CentralBialg.hopfEquivalence

-- Corollary 5.9 with the ambient braiding.
#print axioms Bimonad.Augmentation.compatible_iff
#print axioms Bimonad.Augmented.compatible_central
#print axioms Bimonad.Comparison.pull
#print axioms Bimonad.Comparison.lift
#print axioms Bimonad.CentralBialg.standardHopf
#print axioms Bimonad.CentralBialg.ofBraided_hopf
#print axioms Bimonad.CentralBialg.representable_iff

-- Lemma 6.5, Theorem 6.6 and Corollary 6.7.
#print axioms Bimonad.Induced.middle
#print axioms Bimonad.Induced.lr
#print axioms Bimonad.Induced.comultiplications
#print axioms Bimonad.Induced.u_counit
#print axioms Bimonad.Induced.v_counit
#print axioms Bimonad.Induced.u_iso
#print axioms Bimonad.Induced.v_iso
#print axioms Bimonad.Induced.s_free
#print axioms Bimonad.Induced.s_tensor
#print axioms Bimonad.Induced.s_comul
#print axioms Bimonad.Induced.cocommutative
#print axioms Bimonad.Induced.central
#print axioms Bimonad.Induced.split
#print axioms Bimonad.Induced.tensorComonad
#print axioms Bimonad.Induced.comparison
#print axioms Bimonad.Induced.representation
#print axioms Bimonad.Induced.inCenter

-- Lemma 6.2 and comonoidality in Theorem 6.6.
#print axioms Bimonad.LaxCentralCoalgebra.four_iff
#print axioms Bimonad.LaxCentralCoalgebra.delta_iff
#print axioms Bimonad.LaxCentralCoalgebra.scalar_comonoidal
#print axioms Bimonad.LaxCentralCoalgebra.comonad_iff
#print axioms Bimonad.Induced.comonoidal

-- Section 6.1, cotensorability and the obstruction to Theorem 6.4 in v4.
#print axioms Bimonad.LaxCentralCoalgebra.Cotensorable
#print axioms Bimonad.LaxCentralCoalgebra.bicomodule
#print axioms Bimonad.LaxCentralCoalgebra.create
#print axioms Bimonad.LaxCentralCoalgebra.product
#print axioms Bimonad.Primitive.commutative
#print axioms Bimonad.Primitive.cotensorable
#print axioms Bimonad.Primitive.comodule
#print axioms Bimonad.Primitive.balanced_iff
#print axioms Bimonad.Primitive.kernelIso
#print axioms Bimonad.Primitive.trivial_kernel
#print axioms Bimonad.Primitive.npIso
#print axioms Bimonad.Primitive.leftIso
#print axioms Bimonad.Primitive.rightIso
#print axioms Bimonad.Primitive.sizes
#print axioms Bimonad.Primitive.no_associator
#print axioms Bimonad.Primitive.products
#print axioms Bimonad.Primitive.concrete_sizes
#print axioms Bimonad.Primitive.counterexample

-- A sufficient hypothesis for the monoidal construction in section 6.1.
#print axioms Bimonad.Cotensor.ofCoreflexive
#print axioms Bimonad.Cotensor.cotensorable
#print axioms Bimonad.Cotensor.right_co
#print axioms Bimonad.Cotensor.map
#print axioms Bimonad.Cotensor.left_iff
#print axioms Bimonad.Cotensor.right_iff
#print axioms Bimonad.Cotensor.triple
#print axioms Bimonad.Cotensor.assocIso
#print axioms Bimonad.Cotensor.leftUnitor
#print axioms Bimonad.Cotensor.rightUnitor
#print axioms Bimonad.Cotensor.triangle
#print axioms Bimonad.Cotensor.pentagon
#print axioms Bimonad.Cotensor.monoidal
#print axioms Bimonad.Cotensor.forgetOplax

-- Theorem 6.4 with tensor-stable equalizers.
#print axioms Bimonad.Cotensor.leftIso
#print axioms Bimonad.Cotensor.cofree_tensor
#print axioms Bimonad.Cotensor.cofreeMonoidal
#print axioms Bimonad.Cotensor.adj_monoidal
#print axioms Bimonad.Cotensor.left_hopf
#print axioms Bimonad.Cotensor.swap_comul
#print axioms Bimonad.Cotensor.rightIso
#print axioms Bimonad.Cotensor.right_hopf
#print axioms Bimonad.Cotensor.left_induced
#print axioms Bimonad.Cotensor.right_induced
#print axioms Bimonad.Cotensor.projection_left
#print axioms Bimonad.Cotensor.projection_right
#print axioms Bimonad.Cotensor.hopf

-- Lemma 6.3. Coreflexive equalizers of comodules and their preservation.
#print axioms Bimonad.PreservesCoreflexive.creates
#print axioms Bimonad.PreservesCoreflexive.coalgebras
#print axioms Bimonad.PreservesCoreflexive.forget
#print axioms Bimonad.Cotensor.interchange
#print axioms Bimonad.Cotensor.preservesLeft
#print axioms Bimonad.Cotensor.preservesRight
#print axioms Bimonad.Cotensor.coreflexive

-- Proposition 6.9. Comonadic comparison and the Hopf operators.
#print axioms Bimonad.Induced.MiddleLimit
#print axioms Bimonad.Induced.MiddleStable
#print axioms Bimonad.Induced.pushEquivalence
#print axioms Bimonad.Induced.K
#print axioms Bimonad.Induced.K_co
#print axioms Bimonad.Induced.K_right
#print axioms Bimonad.Induced.K_product
#print axioms Bimonad.Induced.product
#print axioms Bimonad.Induced.product_nat
#print axioms Bimonad.Induced.transport_mu
#print axioms Bimonad.Induced.product_map
#print axioms Bimonad.Induced.IsCotensorComparison
#print axioms Bimonad.Induced.cotensorable
#print axioms Bimonad.Induced.comparison_monoidal
#print axioms Bimonad.Induced.left_of_middle
#print axioms Bimonad.Induced.right_of_middle
#print axioms Bimonad.Induced.preHopf_comparison

-- Lemmas 6.15–6.16 and the three correspondences in Theorem 6.14.
#print axioms Bimonad.Induced.UnitLimit
#print axioms Bimonad.Induced.unit_limit
#print axioms Bimonad.Induced.middle_limit
#print axioms Bimonad.Induced.middle_of_fusion
#print axioms Bimonad.PreservesReflexive.algebras
#print axioms Bimonad.PreservesReflexive.forget
#print axioms Bimonad.Exactness.Base
#print axioms Bimonad.Exactness.A
#print axioms Bimonad.Exactness.B
#print axioms Bimonad.Exactness.Central
#print axioms Bimonad.Exactness.beck
#print axioms Bimonad.Exactness.toMonad
#print axioms Bimonad.Exactness.algebra_base
#print axioms Bimonad.Exactness.free
#print axioms Bimonad.Exactness.comodule_base
#print axioms Bimonad.Exactness.cofree
#print axioms Bimonad.Exactness.toCentral
#print axioms Bimonad.Exactness.middle
#print axioms Bimonad.Exactness.stable
#print axioms Bimonad.Exactness.reconstruction
#print axioms Bimonad.Exactness.chosen
#print axioms Bimonad.Exactness.split_iso
#print axioms Bimonad.Exactness.monoidal
#print axioms Bimonad.Exactness.cofreeIso
#print axioms Bimonad.Exactness.compare_unit
#print axioms Bimonad.Exactness.compare_counit
#print axioms Bimonad.Exactness.cofree_monoidal
#print axioms Bimonad.Exactness.free_round_trip

-- Lemma 4.9 and Remark 4.10. Existence and computation of the cross quotient.
#print axioms Bimonad.Cross.action_f
#print axioms Bimonad.Cross.compatible
#print axioms Bimonad.Cross.extEquiv
#print axioms Bimonad.Cross.extend
#print axioms Bimonad.Cross.adj
#print axioms Bimonad.Cross.unitLift_colimit
#print axioms Bimonad.Cross.hasPairs_of_adj
#print axioms Bimonad.Cross.split
#print axioms Bimonad.Cross.monadic
#print axioms Bimonad.Cross.criteria
#print axioms Bimonad.Cross.hasPairs

-- Propositions 4.3, 4.4 and 4.11. Strict comparison and both inverse formulas.
#print axioms Bimonad.Cross.beck
#print axioms Bimonad.Cross.product
#print axioms Bimonad.Cross.comparison
#print axioms Bimonad.Cross.product_iso
#print axioms Bimonad.Cross.quotient_iso
#print axioms Bimonad.Cross.left_product
#print axioms Bimonad.Cross.right_product
#print axioms Bimonad.Cross.mate_iso
#print axioms Bimonad.Cross.monadMap
#print axioms Bimonad.Cross.inclusion
#print axioms Bimonad.Cross.inclusion_app
#print axioms Bimonad.Cross.restrict_action
#print axioms Bimonad.Cross.restrictIso
#print axioms Bimonad.Cross.product_pairs
#print axioms Bimonad.Cross.productQuotient
#print axioms Bimonad.Cross.quotientProduct
#print axioms Bimonad.Cross.product_inverse
#print axioms Bimonad.Cross.quotient_inverse
#print axioms Bimonad.Cross.bimonadMap
#print axioms Bimonad.Cross.restrictMonoidal
#print axioms Bimonad.Cross.quotientBimonad
#print axioms Bimonad.Cross.inclusion_bimonad
#print axioms Bimonad.Cross.productQuotient_bimonad
#print axioms Bimonad.Cross.quotientProduct_bimonad

-- Lemmas 4.2 and 4.8 and Proposition 4.13, on both sides.
#print axioms Bimonad.Cross.iso_of_free
#print axioms Bimonad.Cross.tensorLeft_preserves
#print axioms Bimonad.Cross.tensorRight_preserves
#print axioms Bimonad.Cross.cancel_left
#print axioms Bimonad.Cross.cancel_right
#print axioms Bimonad.Cross.transfer_left
#print axioms Bimonad.Cross.transfer_right
#print axioms Bimonad.Cross.left_quotient
#print axioms Bimonad.Cross.right_quotient
#print axioms Bimonad.Cross.hopf_quotient

-- Corollary 5.12. Split Hopf monads and the two maps of the retract.
#print axioms Bimonad.Cross.preserves_retract
#print axioms Bimonad.Cross.retract_preserves
#print axioms Bimonad.Cross.section_monoidal
#print axioms Bimonad.Cross.augmentation
#print axioms Bimonad.Cross.augmentation_action
#print axioms Bimonad.Cross.productMap_app
#print axioms Bimonad.Cross.productMap_bimonad
#print axioms Bimonad.Cross.projection_bimonad
#print axioms Bimonad.Cross.projection_app
#print axioms Bimonad.Cross.inclusion_projection
#print axioms Bimonad.Cross.productQuotient_action
#print axioms Bimonad.Cross.inclusion_quotient
#print axioms Bimonad.Cross.quotient_projection
#print axioms Bimonad.Cross.productIso
#print axioms Bimonad.Cross.IsBimonadHom.inv
#print axioms Bimonad.Cross.inclusion_productMap
#print axioms Bimonad.Cross.productMap_projection
#print axioms Bimonad.Cross.augmentedIso_bimonad
#print axioms Bimonad.Cross.change_factor
#print axioms Bimonad.Cross.split_hopf

-- Theorem 7.7. The left regular representation and its coend.
#print axioms Bimonad.Fibre.equivalence
#print axioms Bimonad.Fibre.monadic
#print axioms Bimonad.Fibre.atUnit
#print axioms Bimonad.Fibre.regular
#print axioms Bimonad.Fibre.right
#print axioms Bimonad.Fibre.left
#print axioms Bimonad.Fibre.hopf
#print axioms Bimonad.Fibre.dinatural
#print axioms Bimonad.Fibre.isColimit
#print axioms Bimonad.Fibre.universal
#print axioms Bimonad.Fibre.colimitOfAdj
#print axioms Bimonad.Fibre.adj
#print axioms Bimonad.Fibre.leftAdjoint_obj
#print axioms Bimonad.Fibre.right_hopf
#print axioms Bimonad.Fibre.coend_iff

-- Proposition 7.2 in the bimonad presentation and on generalized elements.
#print axioms Bimonad.Fibre.Detects.test
#print axioms Bimonad.Fibre.regular_detects
#print axioms Bimonad.Fibre.test_left
#print axioms Bimonad.Fibre.test_right
#print axioms Bimonad.Fibre.test_left_pre
#print axioms Bimonad.Fibre.test_right_pre
#print axioms Bimonad.Fibre.module_tests
#print axioms Bimonad.Fibre.extend_induced
#print axioms Bimonad.Fibre.coordinate_left
#print axioms Bimonad.Fibre.coordinate_right
#print axioms Bimonad.Fibre.left_element
#print axioms Bimonad.Fibre.right_element

-- Theorem 7.6 in the bimonad presentation of Theorem 7.1.
#print axioms HopfAlgebroid.Realization
#print axioms HopfAlgebroid.comparison_linear
#print axioms HopfAlgebroid.realize_adj
#print axioms HopfAlgebroid.realize
#print axioms HopfAlgebroid.Realization.pull
#print axioms HopfAlgebroid.regular_action
#print axioms HopfAlgebroid.over_presentation
#print axioms HopfAlgebroid.finite

-- The finite algebra in Theorem 7.6 and restriction along both base maps.
#print axioms HopfAlgebroid.forget_exact
#print axioms HopfAlgebroid.algebra_model
#print axioms HopfAlgebroid.Induced
#print axioms HopfAlgebroid.presentation
#print axioms HopfAlgebroid.Presentation.action
#print axioms HopfAlgebroid.Presentation.intertwine
#print axioms HopfAlgebroid.Presentation.commute
#print axioms HopfAlgebroid.Presentation.enveloping_apply
#print axioms HopfAlgebroid.Presentation.coord_source
#print axioms HopfAlgebroid.Presentation.coord_target
#print axioms HopfAlgebroid.Presentation.coord_map
#print axioms HopfAlgebroid.HasHopfMonad
#print axioms HopfAlgebroid.modules

-- Theorem 7.6. The Takeuchi identities and tensor equivalence.
#print axioms FiniteEilenbergWatts.pair_map
#print axioms FiniteEilenbergWatts.left_pair
#print axioms FiniteEilenbergWatts.right_pair
#print axioms FiniteEilenbergWatts.assoc_pair
#print axioms FiniteEilenbergWatts.pair_span
#print axioms FiniteEilenbergWatts.pair_sum
#print axioms HopfAlgebroid.Presentation.pure_map
#print axioms HopfAlgebroid.Presentation.pure_left
#print axioms HopfAlgebroid.Presentation.pure_right
#print axioms HopfAlgebroid.Presentation.pure_assoc
#print axioms HopfAlgebroid.Presentation.tensor_element
#print axioms HopfAlgebroid.Presentation.regularCoalgebra
#print axioms HopfAlgebroid.Presentation.coalgebra
#print axioms HopfAlgebroid.Presentation.tensorCoord_pure
#print axioms HopfAlgebroid.Presentation.delta_apply
#print axioms HopfAlgebroid.Presentation.eps_apply
#print axioms HopfAlgebroid.Presentation.delta_action
#print axioms HopfAlgebroid.Presentation.eps_source
#print axioms HopfAlgebroid.Presentation.eps_target
#print axioms HopfAlgebroid.Presentation.balance
#print axioms HopfAlgebroid.Presentation.delta_takeuchi
#print axioms HopfAlgebroid.Presentation.expansion
#print axioms HopfAlgebroid.Presentation.shift_simple
#print axioms HopfAlgebroid.Presentation.delta_mul
#print axioms HopfAlgebroid.Presentation.module_tensor
#print axioms HopfAlgebroid.Presentation.module_unit
#print axioms HopfAlgebroid.Presentation.laws
#print axioms HopfAlgebroid.reconstruction

-- Proposition 7.2 in bimodule coordinates.
#print axioms Bimonad.Balanced.Frame.standard
#print axioms Bimonad.Balanced.Frame.Product
#print axioms Bimonad.Balanced.FreeOver.induce
#print axioms Bimonad.Balanced.Frame.Product.free
#print axioms Bimonad.Balanced.Frame.Product.free_op
#print axioms Bimonad.Balanced.Frame.internal
#print axioms Bimonad.Balanced.Frame.Product.equiv
#print axioms Bimonad.Balanced.Frame.closed
#print axioms Bimonad.Balanced.Base.closed_right
#print axioms Bimonad.Balanced.Base.closed_left
#print axioms Bimonad.Balanced.Base.tests
#print axioms Bimonad.Balanced.Base.free_left
#print axioms Bimonad.Balanced.Base.free_right
#print axioms Bimonad.Balanced.Base.quotient_unit
#print axioms Bimonad.Balanced.Base.quotient_relation
#print axioms Bimonad.Balanced.Base.quotient
#print axioms Bimonad.Balanced.Base.domains
#print axioms Bimonad.Balanced.Base.formulas
#print axioms Bimonad.Balanced.extend_mul
#print axioms Bimonad.Balanced.base_mul
#print axioms Bimonad.Balanced.mul_base
#print axioms Bimonad.Balanced.mul_one
#print axioms Bimonad.Balanced.mul_assoc
#print axioms Bimonad.Balanced.add_mul
#print axioms Bimonad.Balanced.mul_add
