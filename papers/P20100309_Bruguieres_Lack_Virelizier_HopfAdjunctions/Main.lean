/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 08:28:16 +08:00
-/
module

public import CatLib.CategoryTheory.Monoidal.Bimonad
public import CatLib.CategoryTheory.Monoidal.Bimonad.LeftDescent
public import CatLib.CategoryTheory.Monoidal.Bimonad.Augmentation.LaxCenter
public import CatLib.CategoryTheory.Monoidal.Bimonad.Augmentation.RegularInverse
public import CatLib.CategoryTheory.Monoidal.Bimonad.Augmentation.Restriction
public import CatLib.CategoryTheory.Monoidal.Bimonad.Augmentation.HopfEquivalence
public import CatLib.CategoryTheory.Monoidal.Bimonad.Augmentation.Representation
public import CatLib.CategoryTheory.Monoidal.Bimonad.Induced.Representation
public import CatLib.CategoryTheory.Monoidal.Bimonad.Induced.Comonoidal
public import CatLib.CategoryTheory.Monoidal.Bimonad.Cotensor.Associativity
public import CatLib.CategoryTheory.Monoidal.Bimonad.Cotensor.Monoidal
public import CatLib.CategoryTheory.Monoidal.Bimonad.Cotensor.Recovery
public import CatLib.CategoryTheory.Monoidal.Bimonad.Cotensor.Preservation
public import CatLib.CategoryTheory.Monoidal.Bimonad.Induced.MonoidalComparison
public import CatLib.CategoryTheory.Monoidal.Bimonad.Induced.RoundTrip
public import CatLib.CategoryTheory.Monoidal.Bimonad.Cross.Monadic
public import CatLib.CategoryTheory.Monoidal.Bimonad.Cross.BimonadInverse
public import CatLib.CategoryTheory.Monoidal.Bimonad.Cross.HopfQuotient
public import CatLib.CategoryTheory.Monoidal.Bimonad.Cross.Split
public import CatLib.CategoryTheory.Monoidal.Bimonad.Fibre.Regular
public import CatLib.CategoryTheory.Monoidal.Bimonad.Fibre.Coordinates
public import CatLib.TensorCategory.HopfAlgebroid.Finite
public import CatLib.TensorCategory.HopfAlgebroid.Modules
public import CatLib.TensorCategory.HopfAlgebroid.Reconstruction
public import CatLib.CategoryTheory.Monoidal.Bimonad.Balanced.Actions

/-! # Hopf monads on monoidal categories

Alain Bruguières, Steve Lack and Alexis Virelizier,
[arXiv:1003.1920v4](https://arxiv.org/abs/1003.1920v4).
-/

open CatLib CatLib.Bimonad CatLib.MonadAlgebras

-- Section 2. Fusion and Hopf operators.
#check leftFusion
#check rightFusion
#check LeftFusionInvertible
#check RightFusionInvertible
#check Adjunction.left
#check Adjunction.right
#check Adjunction.fusion_left
#check Adjunction.fusion_right
#check Adjunction.left_at
#check Adjunction.right_at
#check Adjunction.hopf_iff
#check Adjunction.preHopf_iff
#check Adjunction.left_iff
#check Adjunction.right_iff
#check Adjunction.left_comp
#check Adjunction.right_comp
#check Adjunction.left_iso_comp
#check Adjunction.right_iso_comp
#check CarrierMap.inverse
#check CarrierMap.iso
#check isIso_of_free

-- Proposition 3.5. The induced maps on internal Homs are mates.
#check Adjunction.leftComparison
#check Adjunction.rightComparison
#check Adjunction.left_mate
#check Adjunction.right_mate
#check Adjunction.left_hopf_iff
#check Adjunction.right_hopf_iff

-- Theorem 3.6. Both the general criterion and chosen lifts.
#check Adjunction.left_preserves_iff
#check Adjunction.right_preserves_iff
#check left_closed_iff
#check right_closed_iff
#check leftClosed
#check rightClosed
#check ParametricLifting.transpose
#check ParametricLifting.BinaryAntipode
#check left_comparison
#check right_comparison
#check left_binary_iff
#check right_binary_iff
#check ParametricLifting.antipode
#check ParametricLifting.BinaryAntipode.invertible
#check CarrierMap.Binary.inverse

-- Theorem 3.10.
#check left_dual_of_operator
#check right_dual_of_operator
#check left_unary_iff
#check right_unary_iff

-- Theorem 3.13 and Lemma 3.14.
#check Lifting.functor
#check Lifting.Paired
#check Lifting.Paired.adjunction
#check Lifting.Paired.cell_rev
#check Lifting.Paired.rev_cell
#check Lifting.Paired.unique
#check Lifting.rightLift
#check Lifting.paired_rightLift
#check Lifting.lift_iff

-- Maschke, Theorem 6.11 and Remark 6.12, right side.
#check rightPreHopf_iff
#check maschke_pre
#check RightModule.decomposition
#check RightModule.ofIso
#check RightModule.preserved_of_induce
#check RightModule.fundamental_pre

-- Theorem 6.11, Remark 6.12 and the coinvariant quasi-inverses.
#check cop_right
#check cop_left
#check leftPreHopf_iff
#check RightModule.inclusion
#check RightModule.inverse_limit
#check LeftModule.ofCoaction
#check LeftModule.counit
#check LeftModule.coassoc
#check LeftModule.free_coact
#check LeftModule.fundamental_pre
#check LeftModule.inclusion
#check LeftModule.inverse_limit

-- Lemmas 5.15 and 5.16. Reconstructing the bialgebra on T(𝟙).
#check Augmentation.u
#check Augmentation.v
#check Augmentation.regular
#check Augmentation.regular_right
#check Bimonad.Regular.comparison
#check Bimonad.Regular.ext
#check Bimonad.Regular.σ
#check Bimonad.Regular.s_tensor
#check Bimonad.Regular.mon
#check Bimonad.Regular.m_cross
#check Bimonad.Regular.comon
#check Bimonad.Regular.s_diagonal
#check Bimonad.Regular.m_diagonal
#check Bimonad.Regular.reconstruct
#check Bimonad.Regular.invertible
#check Bimonad.Regular.normalForm
#check Bimonad.Regular.u_mul
#check Bimonad.Regular.u_tensor
#check Bimonad.Regular.u_augmentation
#check Bimonad.Regular.u_one

-- Lemmas 5.3 and 5.16, Theorem 5.17.
#check Augmentation.inverse_formula
#check LaxCentralCoalgebra.split
#check LaxCentralCoalgebra.oplax
#check LaxCentralBialgebra.bimonad
#check LaxCentralBialgebra.augmentation
#check LaxCentralBialgebra.u_f
#check LaxCentralBialgebra.v_f
#check LaxCentralBialgebra.regular
#check Bimonad.Augmented.Hom.counit
#check Bimonad.Augmented.Hom.u
#check Bimonad.Augmented.Hom.v
#check Bimonad.Augmented.central
#check Bimonad.Augmented.monadIso
#check Bimonad.Augmented.comparison
#check Bimonad.Augmented.comparison_app
#check CentralBialg.realization
#check CentralBialg.atUnit
#check CentralBialg.determined
#check CentralBialg.atUnit_slide
#check CentralBialg.atUnit_comul
#check CentralBialg.recover
#check CentralBialg.recover_map
#check CentralBialg.image_iff
#check CentralBialg.equivalence

-- Lemma 5.1(a), Proposition 5.4(a) and Corollary 5.18(a).
#check Bimonad.Galois.fusion_iff
#check Bimonad.Galois.left
#check Bimonad.Galois.right
#check Bimonad.LaxCentralBialgebra.antipode_cross
#check Bimonad.CentralBialg.left_criterion
#check Bimonad.Augmentation.left_pre_iff
#check Bimonad.Augmentation.right_pre_iff
#check Bimonad.CentralBialg.leftEquivalence

-- Lemma 5.1(b), Proposition 5.4(b), Theorem 5.7 and Corollary 5.18(b).
#check Bimonad.LaxCentralBialgebra.opFusion_factor
#check Bimonad.LaxCentralBialgebra.opFusion_iff
#check Bimonad.LaxCentralBialgebra.right_factor
#check Bimonad.LaxCentralBialgebra.crossing_of_pre
#check Bimonad.CentralBialg.right_criterion
#check Bimonad.LaxCentralBialgebra.inCenter
#check Bimonad.LaxCentralBialgebra.Antipode.hopf
#check Bimonad.LaxCentralBialgebra.Antipode.inverse
#check Bimonad.LaxCentralBialgebra.Antipode.inverse_opposite
#check Bimonad.CentralBialg.criterion
#check Bimonad.CentralBialg.hopfEquivalence

-- Corollary 5.9 with the ambient braiding.
#check Bimonad.Augmentation.compatible_iff
#check Bimonad.Augmented.compatible_central
#check Bimonad.Comparison.pull
#check Bimonad.Comparison.lift
#check Bimonad.CentralBialg.standardHopf
#check Bimonad.CentralBialg.ofBraided_hopf
#check Bimonad.CentralBialg.representable_iff

-- Lemma 6.5, Theorem 6.6 and Corollary 6.7.
#check Bimonad.Induced.middle
#check Bimonad.Induced.lr
#check Bimonad.Induced.comultiplications
#check Bimonad.Induced.u_counit
#check Bimonad.Induced.v_counit
#check Bimonad.Induced.u_iso
#check Bimonad.Induced.v_iso
#check Bimonad.Induced.s_free
#check Bimonad.Induced.s_tensor
#check Bimonad.Induced.s_comul
#check Bimonad.Induced.cocommutative
#check Bimonad.Induced.central
#check Bimonad.Induced.split
#check Bimonad.Induced.tensorComonad
#check Bimonad.Induced.comparison
#check Bimonad.Induced.representation
#check Bimonad.Induced.inCenter

-- Lemma 6.2 and comonoidality in Theorem 6.6.
#check Bimonad.LaxCentralCoalgebra.four_iff
#check Bimonad.LaxCentralCoalgebra.delta_iff
#check Bimonad.LaxCentralCoalgebra.scalar_comonoidal
#check Bimonad.LaxCentralCoalgebra.comonad_iff
#check Bimonad.Induced.comonoidal

-- Section 6.1, cotensorability and the obstruction to Theorem 6.4 in v4.
#check Bimonad.LaxCentralCoalgebra.Cotensorable
#check Bimonad.LaxCentralCoalgebra.bicomodule
#check Bimonad.LaxCentralCoalgebra.create
#check Bimonad.LaxCentralCoalgebra.product
#check Bimonad.Primitive.commutative
#check Bimonad.Primitive.cotensorable
#check Bimonad.Primitive.comodule
#check Bimonad.Primitive.balanced_iff
#check Bimonad.Primitive.kernelIso
#check Bimonad.Primitive.trivial_kernel
#check Bimonad.Primitive.npIso
#check Bimonad.Primitive.leftIso
#check Bimonad.Primitive.rightIso
#check Bimonad.Primitive.sizes
#check Bimonad.Primitive.no_associator
#check Bimonad.Primitive.products
#check Bimonad.Primitive.concrete_sizes
#check Bimonad.Primitive.counterexample

-- A sufficient hypothesis for the monoidal construction in section 6.1.
#check Bimonad.Cotensor.ofCoreflexive
#check Bimonad.Cotensor.cotensorable
#check Bimonad.Cotensor.right_co
#check Bimonad.Cotensor.map
#check Bimonad.Cotensor.left_iff
#check Bimonad.Cotensor.right_iff
#check Bimonad.Cotensor.triple
#check Bimonad.Cotensor.assocIso
#check Bimonad.Cotensor.leftUnitor
#check Bimonad.Cotensor.rightUnitor
#check Bimonad.Cotensor.triangle
#check Bimonad.Cotensor.pentagon
#check Bimonad.Cotensor.monoidal
#check Bimonad.Cotensor.forgetOplax

-- Theorem 6.4 with tensor-stable equalizers.
#check Bimonad.Cotensor.leftIso
#check Bimonad.Cotensor.cofree_tensor
#check Bimonad.Cotensor.cofreeMonoidal
#check Bimonad.Cotensor.adj_monoidal
#check Bimonad.Cotensor.left_hopf
#check Bimonad.Cotensor.swap_comul
#check Bimonad.Cotensor.rightIso
#check Bimonad.Cotensor.right_hopf
#check Bimonad.Cotensor.left_induced
#check Bimonad.Cotensor.right_induced
#check Bimonad.Cotensor.projection_left
#check Bimonad.Cotensor.projection_right
#check Bimonad.Cotensor.hopf

-- Lemma 6.3. Coreflexive equalizers of comodules and their preservation.
#check Bimonad.PreservesCoreflexive.creates
#check Bimonad.PreservesCoreflexive.coalgebras
#check Bimonad.PreservesCoreflexive.forget
#check Bimonad.Cotensor.interchange
#check Bimonad.Cotensor.preservesLeft
#check Bimonad.Cotensor.preservesRight
#check Bimonad.Cotensor.coreflexive

-- Proposition 6.9. Comonadic comparison and the Hopf operators.
#check Bimonad.Induced.MiddleLimit
#check Bimonad.Induced.MiddleStable
#check Bimonad.Induced.pushEquivalence
#check Bimonad.Induced.K
#check Bimonad.Induced.K_co
#check Bimonad.Induced.K_right
#check Bimonad.Induced.K_product
#check Bimonad.Induced.product
#check Bimonad.Induced.product_nat
#check Bimonad.Induced.transport_mu
#check Bimonad.Induced.product_map
#check Bimonad.Induced.IsCotensorComparison
#check Bimonad.Induced.cotensorable
#check Bimonad.Induced.comparison_monoidal
#check Bimonad.Induced.left_of_middle
#check Bimonad.Induced.right_of_middle
#check Bimonad.Induced.preHopf_comparison

-- Lemmas 6.15–6.16 and the three correspondences in Theorem 6.14.
#check Bimonad.Induced.UnitLimit
#check Bimonad.Induced.unit_limit
#check Bimonad.Induced.middle_limit
#check Bimonad.Induced.middle_of_fusion
#check Bimonad.PreservesReflexive.algebras
#check Bimonad.PreservesReflexive.forget
#check Bimonad.Exactness.Base
#check Bimonad.Exactness.A
#check Bimonad.Exactness.B
#check Bimonad.Exactness.Central
#check Bimonad.Exactness.beck
#check Bimonad.Exactness.toMonad
#check Bimonad.Exactness.algebra_base
#check Bimonad.Exactness.free
#check Bimonad.Exactness.comodule_base
#check Bimonad.Exactness.cofree
#check Bimonad.Exactness.toCentral
#check Bimonad.Exactness.middle
#check Bimonad.Exactness.stable
#check Bimonad.Exactness.reconstruction
#check Bimonad.Exactness.chosen
#check Bimonad.Exactness.split_iso
#check Bimonad.Exactness.monoidal
#check Bimonad.Exactness.cofreeIso
#check Bimonad.Exactness.compare_unit
#check Bimonad.Exactness.compare_counit
#check Bimonad.Exactness.cofree_monoidal
#check Bimonad.Exactness.free_round_trip

-- Lemma 4.9 and Remark 4.10. Existence and computation of the cross quotient.
#check Bimonad.Cross.action_f
#check Bimonad.Cross.compatible
#check Bimonad.Cross.extEquiv
#check Bimonad.Cross.extend
#check Bimonad.Cross.adj
#check Bimonad.Cross.unitLift_colimit
#check Bimonad.Cross.hasPairs_of_adj
#check Bimonad.Cross.split
#check Bimonad.Cross.monadic
#check Bimonad.Cross.criteria
#check Bimonad.Cross.hasPairs

-- Propositions 4.3, 4.4 and 4.11. Strict comparison and both inverse formulas.
#check Bimonad.Cross.beck
#check Bimonad.Cross.product
#check Bimonad.Cross.comparison
#check Bimonad.Cross.product_iso
#check Bimonad.Cross.quotient_iso
#check Bimonad.Cross.left_product
#check Bimonad.Cross.right_product
#check Bimonad.Cross.mate_iso
#check Bimonad.Cross.monadMap
#check Bimonad.Cross.inclusion
#check Bimonad.Cross.inclusion_app
#check Bimonad.Cross.restrict_action
#check Bimonad.Cross.restrictIso
#check Bimonad.Cross.product_pairs
#check Bimonad.Cross.productQuotient
#check Bimonad.Cross.quotientProduct
#check Bimonad.Cross.product_inverse
#check Bimonad.Cross.quotient_inverse
#check Bimonad.Cross.bimonadMap
#check Bimonad.Cross.restrictMonoidal
#check Bimonad.Cross.quotientBimonad
#check Bimonad.Cross.inclusion_bimonad
#check Bimonad.Cross.productQuotient_bimonad
#check Bimonad.Cross.quotientProduct_bimonad

-- Lemmas 4.2 and 4.8 and Proposition 4.13, on both sides.
#check Bimonad.Cross.iso_of_free
#check Bimonad.Cross.tensorLeft_preserves
#check Bimonad.Cross.tensorRight_preserves
#check Bimonad.Cross.cancel_left
#check Bimonad.Cross.cancel_right
#check Bimonad.Cross.transfer_left
#check Bimonad.Cross.transfer_right
#check Bimonad.Cross.left_quotient
#check Bimonad.Cross.right_quotient
#check Bimonad.Cross.hopf_quotient

-- Corollary 5.12. Split Hopf monads and the two maps of the retract.
#check Bimonad.Cross.preserves_retract
#check Bimonad.Cross.retract_preserves
#check Bimonad.Cross.section_monoidal
#check Bimonad.Cross.augmentation
#check Bimonad.Cross.augmentation_action
#check Bimonad.Cross.productMap_app
#check Bimonad.Cross.productMap_bimonad
#check Bimonad.Cross.projection_bimonad
#check Bimonad.Cross.projection_app
#check Bimonad.Cross.inclusion_projection
#check Bimonad.Cross.productQuotient_action
#check Bimonad.Cross.inclusion_quotient
#check Bimonad.Cross.quotient_projection
#check Bimonad.Cross.productIso
#check Bimonad.Cross.IsBimonadHom.inv
#check Bimonad.Cross.inclusion_productMap
#check Bimonad.Cross.productMap_projection
#check Bimonad.Cross.augmentedIso_bimonad
#check Bimonad.Cross.change_factor
#check Bimonad.Cross.split_hopf

-- Theorem 7.7. The left regular representation and its coend.
#check Bimonad.Fibre.equivalence
#check Bimonad.Fibre.monadic
#check Bimonad.Fibre.atUnit
#check Bimonad.Fibre.regular
#check Bimonad.Fibre.right
#check Bimonad.Fibre.left
#check Bimonad.Fibre.hopf
#check Bimonad.Fibre.dinatural
#check Bimonad.Fibre.isColimit
#check Bimonad.Fibre.universal
#check Bimonad.Fibre.colimitOfAdj
#check Bimonad.Fibre.adj
#check Bimonad.Fibre.leftAdjoint_obj
#check Bimonad.Fibre.right_hopf
#check Bimonad.Fibre.coend_iff

-- Proposition 7.2 in the bimonad presentation and on generalized elements.
#check Bimonad.Fibre.Detects.test
#check Bimonad.Fibre.regular_detects
#check Bimonad.Fibre.test_left
#check Bimonad.Fibre.test_right
#check Bimonad.Fibre.test_left_pre
#check Bimonad.Fibre.test_right_pre
#check Bimonad.Fibre.module_tests
#check Bimonad.Fibre.extend_induced
#check Bimonad.Fibre.coordinate_left
#check Bimonad.Fibre.coordinate_right
#check Bimonad.Fibre.left_element
#check Bimonad.Fibre.right_element

-- Theorem 7.6 in the bimonad presentation of Theorem 7.1.
#check HopfAlgebroid.Realization
#check HopfAlgebroid.comparison_linear
#check HopfAlgebroid.realize_adj
#check HopfAlgebroid.realize
#check HopfAlgebroid.Realization.pull
#check HopfAlgebroid.regular_action
#check HopfAlgebroid.over_presentation
#check HopfAlgebroid.finite

-- The finite algebra in Theorem 7.6 and restriction along both base maps.
#check HopfAlgebroid.forget_exact
#check HopfAlgebroid.algebra_model
#check HopfAlgebroid.Induced
#check HopfAlgebroid.presentation
#check HopfAlgebroid.Presentation.action
#check HopfAlgebroid.Presentation.intertwine
#check HopfAlgebroid.Presentation.commute
#check HopfAlgebroid.Presentation.enveloping_apply
#check HopfAlgebroid.Presentation.coord_source
#check HopfAlgebroid.Presentation.coord_target
#check HopfAlgebroid.Presentation.coord_map
#check HopfAlgebroid.HasHopfMonad
#check HopfAlgebroid.modules

-- Theorem 7.6. The Takeuchi identities and tensor equivalence.
#check FiniteEilenbergWatts.pair_map
#check FiniteEilenbergWatts.left_pair
#check FiniteEilenbergWatts.right_pair
#check FiniteEilenbergWatts.assoc_pair
#check FiniteEilenbergWatts.pair_span
#check FiniteEilenbergWatts.pair_sum
#check HopfAlgebroid.Presentation.pure_map
#check HopfAlgebroid.Presentation.pure_left
#check HopfAlgebroid.Presentation.pure_right
#check HopfAlgebroid.Presentation.pure_assoc
#check HopfAlgebroid.Presentation.tensor_element
#check HopfAlgebroid.Presentation.regularCoalgebra
#check HopfAlgebroid.Presentation.coalgebra
#check HopfAlgebroid.Presentation.tensorCoord_pure
#check HopfAlgebroid.Presentation.delta_apply
#check HopfAlgebroid.Presentation.eps_apply
#check HopfAlgebroid.Presentation.delta_action
#check HopfAlgebroid.Presentation.eps_source
#check HopfAlgebroid.Presentation.eps_target
#check HopfAlgebroid.Presentation.balance
#check HopfAlgebroid.Presentation.delta_takeuchi
#check HopfAlgebroid.Presentation.expansion
#check HopfAlgebroid.Presentation.shift_simple
#check HopfAlgebroid.Presentation.delta_mul
#check HopfAlgebroid.Presentation.module_tensor
#check HopfAlgebroid.Presentation.module_unit
#check HopfAlgebroid.Presentation.laws
#check HopfAlgebroid.reconstruction

-- Proposition 7.2 in bimodule coordinates.
#check Bimonad.Balanced.Frame.standard
#check Bimonad.Balanced.Frame.Product
#check Bimonad.Balanced.FreeOver.induce
#check Bimonad.Balanced.Frame.Product.free
#check Bimonad.Balanced.Frame.Product.free_op
#check Bimonad.Balanced.Frame.internal
#check Bimonad.Balanced.Frame.Product.equiv
#check Bimonad.Balanced.Frame.closed
#check Bimonad.Balanced.Base.closed_right
#check Bimonad.Balanced.Base.closed_left
#check Bimonad.Balanced.Base.tests
#check Bimonad.Balanced.Base.free_left
#check Bimonad.Balanced.Base.free_right
#check Bimonad.Balanced.Base.quotient_unit
#check Bimonad.Balanced.Base.quotient_relation
#check Bimonad.Balanced.Base.quotient
#check Bimonad.Balanced.Base.domains
#check Bimonad.Balanced.Base.formulas
#check Bimonad.Balanced.extend_mul
#check Bimonad.Balanced.base_mul
#check Bimonad.Balanced.mul_base
#check Bimonad.Balanced.mul_one
#check Bimonad.Balanced.mul_assoc
#check Bimonad.Balanced.add_mul
#check Bimonad.Balanced.mul_add
