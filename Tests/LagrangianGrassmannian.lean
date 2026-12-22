/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 02:08:35 +08:00
-/
import CatLib.FusionCategory.Center.InductionHom
import CatLib.FusionCategory.Center.GrassmannianMorita
import CatLib.TensorCategory.Center.MoritaInverse
import CatLib.TensorCategory.Center.InverseCriterion
import CatLib.TensorCategory.Module.Orbit.Lines
import CatLib.GroupTheory.Bitransitive
import CatLib.FusionCategory.Pointed.Bitransitive.Stabilizer
import CatLib.FusionCategory.Pointed.Bitransitive.TwoFactors
import CatLib.FusionCategory.Pointed.Bitransitive.Reverse
import CatLib.FusionCategory.Pointed.Bitransitive.Direction
import CatLib.FusionCategory.Pointed.CyclicOrbit.Complement
import CatLib.FusionCategory.Pointed.CyclicOrbit.Odd
import CatLib.FusionCategory.Pointed.CyclicOrbit.Dihedral
import CatLib.FusionCategory.Pointed.CyclicOrbit.PrimePower
import CatLib.FusionCategory.Pointed.CyclicOrbit.PrimePairGroup
import CatLib.FusionCategory.Pointed.CyclicOrbit.Restriction
import CatLib.FusionCategory.Pointed.Classical.Permutation
import CatLib.FusionCategory.Pointed.Classical.Singleton
import CatLib.FusionCategory.Pointed.Classical.Quaternion
import CatLib.GroupTheory.OrderEight.DihedralOuter
import CatLib.FusionCategory.Pointed.Classical.Square
import CatLib.FusionCategory.Pointed.Classical.FourLetters

/-! # The action on Lagrangian subcategories of the untwisted center -/

open CatLib CatLib.TwistedGradedVec CatLib.FusionCenter

-- Proposition 4.1 and the description of tensor autoequivalences.
#print axioms ScalarCocycle.classes_eq_iff
#print axioms ScalarCocycle.classes_surjective
#print axioms ScalarCocycle.pull_inner
#print axioms ScalarCocycle.outerAction_apply
#print axioms scalarAuto_tensor
#print axioms scalarAuto_comp
#print axioms scalarAuto_congr
#print axioms isAssociatorGauge_of_lineScalars
#print axioms lineScalars_tensor
#print axioms changeTwist_scalar
#print axioms exists_scalarAuto
#print axioms scalarAuto_degree_eq
#print axioms realizeAut_bijective
#print axioms tensorAutEquiv

-- Proposition 6.5 on the kernel of induction.
#print axioms RegularTransport.projection
#print axioms RegularTransport.multiply_apply
#print axioms KernelTest.coeff_mul
#print axioms KernelTest.necessary
#print axioms innerTransport
#print axioms inductionClass_mul
#print axioms inductionClass_eq_one_iff

-- Induction, Remark 6.6 and Lemma 6.10.
#print axioms freeInduction_monoidal
#print axioms descend_of_algebra
#print axioms monoidallyIsomorphic_of_forget
#print axioms isInduced_iff
#print axioms canonicalIso
#print axioms induction_image
#print axioms induce_eq_iff
#print axioms induce_comp
#print axioms induce_eq_one_iff
#print axioms induce_id
#print axioms induce_injective
#print axioms mem_stabilizer_iff_induced
#print axioms inductionHom
#print axioms inductionHom_apply
#print axioms inductionHom_ker
#print axioms inductionHom_range

-- Remark 7.5. Detect the associator and remember the representation image.
#print axioms module_count_lt_of_twist
#print axioms morita_untwisted_iff
#print axioms equivalent_of_morita_untwisted
#print axioms CentralCondensation.exists_pointedCenter_with_multiplicities
#print axioms HasIndependentAction.exists_marked_center_over
#print axioms HasIndependentAction.exists_marked_center
#print axioms Deequivariantization.functions_faithful
#print axioms Deequivariantization.simple_image_iff_functions
#print axioms Deequivariantization.marked_presentation
#print axioms marked_untwisted_center

-- Equations (25)–(26), Proposition 7.6 and equation (31).
#print axioms BraidedAutEquivClass.finite
#print axioms BraidedAutEquivClass.smul_eq_iff
#print axioms BraidedAutEquivClass.smul_eq_iff_simple
#print axioms ClosedSimpleClasses.ribbonLagrangian_iff_tannakian
#print axioms ClosedSimpleClasses.IsRibbonLagrangian.smul_over
#print axioms ClosedSimpleClasses.IsRibbonLagrangian.smul
#print axioms centerRibbon_perron
#print axioms centerRibbon_positive
#print axioms grassmannian
#print axioms RepCopy
#print axioms canonicalCopy
#print axioms RepCopy.presentation
#print axioms RepCopy.lagrangian
#print axioms RepCopy.marked
#print axioms RepCopy.smul
#print axioms RepCopy.transitive
#print axioms RepCopy.orbit
#print axioms representationOrbit
#print axioms representationOrbit_le
#print axioms representationOrbit_pretransitive
#print axioms RepCopy.stabilizer_index
#print axioms RepCopy.order

-- The canonical algebra and the geometric part of Corollary 7.8.
#print axioms fullSupport_bot_of_unitMultiplicity
#print axioms regularLagrangian_unique
#print axioms canonicalMultiplicity
#print axioms canonicalCopy_multiplicity
#print axioms canonicalCopy_algebra
#print axioms canonicalCopy_support
#print axioms mem_stabilizer_iff
#print axioms grassmannian_subsingleton
#print axioms stabilizer_eq_top

-- Corollary 6.9, equation (30), Corollaries 7.7 and 7.8.
#print axioms mem_stabilizer_iff_parameters
#print axioms secondInduction_apply
#print axioms outerInduction_apply
#print axioms induction_conj
#print axioms parameterAction_injective
#print axioms range_parameterAction
#print axioms stabilizerEquiv
#print axioms stabilizerEquiv_apply
#print axioms centerAut_order
#print axioms centerAutEquiv

-- Example 6.11 and Proposition 7.11.
#print axioms induced_crossing
#print axioms induced_transport
#print axioms ActsBy.induce
#print axioms induction_action

-- Theorem 6.2 and Corollaries 7.7–7.8 on exact Morita classes.
#print axioms MoritaClasses.leftToRight
#print axioms MoritaClasses.leftToRight_mk
#print axioms MoritaClasses.leftToRight_product
#print axioms TwistedGradedVec.brauerPicard_order
#print axioms TwistedGradedVec.brauerPicardEquiv
#print axioms stabilizerBimodule
#print axioms stabilizerBimodule_injective
#print axioms mem_stabilizerBimodule_iff

-- Theorem 6.2, existence of the relative products and inverses.
#print axioms CatLib.MoritaModule.exists_product
#print axioms CatLib.MoritaClasses.mul_eq_iff_product
#print axioms CatLib.MoritaModule.exists_inverse
#print axioms CatLib.MoritaModule.inv_eq_iff

-- Theorem 6.2, multiplication and inversion for the given bimodules.
#print axioms CatLib.BimoduleCategory.recovered_bimodule
#print axioms CatLib.BimoduleCategory.dualTranslations_iff
#print axioms CatLib.BimoduleCategory.exists_product
#print axioms CatLib.BimoduleCategory.mul_eq_iff_product
#print axioms CatLib.BimoduleCategory.inv_eq_iff

-- The module isomorphism test used in the stabilizer calculation.
#print axioms CatLib.ModuleFunctor.Returns.naturality
#print axioms CatLib.ModuleFunctor.Returns.extend
#print axioms CatLib.ModuleFunctor.Returns.iso
#print axioms CatLib.ModuleFunctor.isomorphic_iff_returns
#print axioms CatLib.ModuleFunctor.dense_of_orbit
#print axioms CatLib.ModuleFunctor.returns_iff_stabilizer

-- Proposition 5.2, group conditions.
#print axioms CatLib.Bitransitive.row
#print axioms CatLib.Bitransitive.col
#print axioms CatLib.Bitransitive.abelian
#print axioms CatLib.Bitransitive.admissible_iff

-- The translation kernel at a simple base point.
#print axioms CatLib.BimoduleCategory.trivial_translation_iff
#print axioms CatLib.BimoduleCategory.transitive_of_equivalence
#print axioms CatLib.BimoduleCategory.pointed_kernel_iff
#print axioms CatLib.TwistedGradedVec.line_orbit_iff
#print axioms CatLib.TwistedGradedVec.translation_line_iff
#print axioms CatLib.TwistedGradedVec.translation_kernel_iff

-- Nikshych–Riepel, Lemma 5.1 and Proposition 5.2.
#print axioms CatLib.GradedVec.Interchange.swap
#print axioms CatLib.TwistedGradedVec.axes_exist
#print axioms CatLib.TwistedGradedVec.Axes.bimodule
#print axioms CatLib.TwistedGradedVec.Axes.lineator
#print axioms CatLib.RightModules.element_square
#print axioms CatLib.TwistedGradedVec.SubgroupDatum.square_iff
#print axioms CatLib.TwistedGradedVec.SubgroupDatum.return_iff
#print axioms CatLib.TwistedGradedVec.SubgroupDatum.left_transitive_iff
#print axioms CatLib.TwistedGradedVec.SubgroupDatum.translation_trivial_iff
#print axioms CatLib.TwistedGradedVec.SubgroupDatum.dual_iff_admissible
#print axioms CatLib.TwistedGradedVec.TwoFactors.exists_axes
#print axioms CatLib.TwistedGradedVec.TwoFactors.invertible_iff

-- Inversion of degrees with the plain tensor flip.
#print axioms CatLib.GradedVec.Reverse.tensor_apply
#print axioms CatLib.GradedVec.Reverse.swap
#print axioms CatLib.GradedVec.Reverse.assoc
#print axioms CatLib.TwistedGradedVec.inversion
#print axioms CatLib.TwistedGradedVec.inversionLine
#print axioms CatLib.TwistedGradedVec.axes
#print axioms CatLib.TwistedGradedVec.TwoFactors.standard

-- Equation (33), preimage formula and obstruction for the image.
#print axioms CatLib.CentralTranslationComparison.project
#print axioms CatLib.CentralTranslationComparison.separating
#print axioms CatLib.CentralReturn.crossing
#print axioms CatLib.MoritaModule.separating
#print axioms CatLib.MoritaModule.right_stabilizer
#print axioms CatLib.TwistedGradedVec.canonical_sum
#print axioms CatLib.TwistedGradedVec.Axes.crossing
#print axioms CatLib.TwistedGradedVec.Axes.push_plain
#print axioms CatLib.TwistedGradedVec.Axes.act_plain
#print axioms CatLib.TwistedGradedVec.SubgroupDatum.square_scaled_iff
#print axioms CatLib.TwistedGradedVec.SubgroupDatum.square_scalar
#print axioms CatLib.TwistedGradedVec.detect_line
#print axioms CatLib.TwistedGradedVec.flux_returns
#print axioms CatLib.TwistedGradedVec.SubgroupDatum.restricted_transport
#print axioms CatLib.TwistedGradedVec.TwoFactors.equivalence
#print axioms CatLib.TwistedGradedVec.TwoFactors.model
#print axioms CatLib.TwistedGradedVec.TwoFactors.preimage
#print axioms CatLib.TwistedGradedVec.TwoFactors.image_flux
#print axioms CatLib.TwistedGradedVec.TwoFactors.image_bound
#print axioms CatLib.TwistedGradedVec.TwoFactors.Klein.admissible
#print axioms CatLib.TwistedGradedVec.TwoFactors.Klein.different
#print axioms CatLib.TwistedGradedVec.TwoFactors.Klein.counterexample

-- Intersection dimensions and the cyclic case of Lemma 11.5.
#print axioms CatLib.DoubleTriple.Alternating.cyclic
#print axioms CatLib.DoubleTriple.diagonal_alternating
#print axioms CatLib.DoubleTriple.Alternating.eq_diagonal
#print axioms CatLib.DoubleTriple.diagonal_intersection
#print axioms CatLib.DoubleTriple.diagonal_intersection_dim
#print axioms CatLib.BraidedAutEquivClass.fpDim_smul_inf
#print axioms CatLib.TwistedGradedVec.canonical_diagonal
#print axioms CatLib.TwistedGradedVec.diagonal_image
#print axioms CatLib.TwistedGradedVec.complementary_supports
#print axioms CatLib.TwistedGradedVec.orbit_square

-- Proposition 11.3 and the size of the distinguished orbit.
#print axioms CatLib.TwistedGradedVec.TwoFactors.graph_admissible
#print axioms CatLib.TwistedGradedVec.TwoFactors.Affine.law_cocycle
#print axioms CatLib.TwistedGradedVec.TwoFactors.Affine.admissible
#print axioms CatLib.TwistedGradedVec.TwoFactors.Affine.character
#print axioms CatLib.TwistedGradedVec.TwoFactors.realize
#print axioms CatLib.Dihedral.maximal
#print axioms CatLib.Dihedral.detects
#print axioms CatLib.Dihedral.rotor_card
#print axioms CatLib.Dihedral.complement_iff
#print axioms CatLib.Dihedral.Unitary.bijective
#print axioms CatLib.Dihedral.Unitary.card
#print axioms CatLib.Dihedral.dual_scale
#print axioms CatLib.Dihedral.realize
#print axioms CatLib.Dihedral.point_injective
#print axioms CatLib.Dihedral.point_surjective
#print axioms CatLib.Dihedral.distinguished
#print axioms CatLib.Dihedral.orbit_card

-- Odd dihedral groups, Lemma 11.1, Corollary 11.2 and Remark 11.4 through Corollary 11.6.
#print axioms CatLib.ScalarCocycle.monomial
#print axioms CatLib.ScalarCocycle.pow_index
#print axioms CatLib.ScalarCocycle.cyclic
#print axioms CatLib.ScalarCocycle.cyclic_index
#print axioms CatLib.ScalarCocycle.coprime_indices
#print axioms CatLib.SquareAction.elementary
#print axioms CatLib.SquareAction.squares
#print axioms CatLib.SquareAction.regular
#print axioms CatLib.SquareAction.kernel
#print axioms CatLib.SquareAction.image
#print axioms CatLib.TwistedGradedVec.outerStabilizer
#print axioms CatLib.TwistedGradedVec.cyclic_kernel
#print axioms CatLib.TwistedGradedVec.cyclic_image
#print axioms CatLib.TwistedGradedVec.cyclic_sequence
#print axioms CatLib.Dihedral.ker_project
#print axioms CatLib.Dihedral.surjective
#print axioms CatLib.Dihedral.outerEquiv
#print axioms CatLib.Dihedral.multiplier
#print axioms CatLib.Dihedral.stabilizer
#print axioms CatLib.Dihedral.kernel
#print axioms CatLib.Dihedral.image
#print axioms CatLib.Dihedral.exact_sequence

-- Remark 11.7 and the primitive weight test for a swap of Lagrangians.
#print axioms CatLib.LinkEigen.swap
#print axioms CatLib.LinkEigen.iso
#print axioms CatLib.LinkEigen.map
#print axioms CatLib.TwistedGradedVec.Weight.link
#print axioms CatLib.TwistedGradedVec.weight_of_link
#print axioms CatLib.TwistedGradedVec.Weight.generates
#print axioms CatLib.TwistedGradedVec.Weight.at_generator
#print axioms CatLib.TwistedGradedVec.Weight.conj
#print axioms CatLib.TwistedGradedVec.HasFlux.conjugate
#print axioms CatLib.TwistedGradedVec.class_sum_scalar
#print axioms CatLib.TwistedGradedVec.Weight.power_sums
#print axioms CatLib.TwistedGradedVec.Weight.conjugate
#print axioms CatLib.TwistedGradedVec.regular_weight
#print axioms CatLib.TwistedGradedVec.simple_flux
#print axioms CatLib.TwistedGradedVec.diagonal_test
#print axioms CatLib.TwistedGradedVec.square_flux
#print axioms CatLib.TwistedGradedVec.swap_conjugate
#print axioms CatLib.TwistedGradedVec.swap_involution
#print axioms CatLib.TwistedGradedVec.reflection
#print axioms CatLib.GeneralizedDihedral.exists_iso
#print axioms CatLib.Dihedral.inner
#print axioms CatLib.Dihedral.index_two
#print axioms CatLib.Dihedral.outside
#print axioms CatLib.Dihedral.prime_power

-- Nonabelian groups of order pq, Lemmas 10.1 and 10.2 and equation (44).
#print axioms CatLib.Dihedral.cyclic
#print axioms CatLib.PrimeProduct.exists_frame
#print axioms CatLib.PrimeProduct.Frame.generates
#print axioms CatLib.PrimeProduct.Frame.parts
#print axioms CatLib.PrimeProduct.Frame.faithful
#print axioms CatLib.PrimeProduct.Frame.maximal
#print axioms CatLib.PrimeProduct.Frame.inner
#print axioms CatLib.PrimeProduct.Frame.outerEquiv
#print axioms CatLib.PrimeProduct.Frame.outerCyclic
#print axioms CatLib.PrimeProduct.Frame.dual
#print axioms CatLib.PrimeProduct.Frame.realize
#print axioms CatLib.PrimeProduct.Frame.points
#print axioms CatLib.PrimeProduct.Frame.index_two
#print axioms CatLib.PrimeProduct.Frame.multiplier
#print axioms CatLib.PrimeProduct.Frame.outside
#print axioms CatLib.PrimeProduct.outer
#print axioms CatLib.PrimeProduct.orbit_size
#print axioms CatLib.PrimeProduct.involution
#print axioms CatLib.PrimeProduct.dihedral

-- Failure of the restriction claimed in the proof of Lemma 10.2 for odd p.
#print axioms CatLib.ScalarCocycle.along_inner
#print axioms CatLib.ScalarCocycle.along_power
#print axioms CatLib.PrimeProduct.Frame.pair_injective
#print axioms CatLib.PrimeProduct.Frame.generated
#print axioms CatLib.PrimeProduct.Frame.power
#print axioms CatLib.PrimeProduct.Frame.scale_ne
#print axioms CatLib.PrimeProduct.Frame.restriction_zero
#print axioms CatLib.PrimeProduct.Frame.not_surjective

-- Equation (34) and the reduction in Remark 8.2.
#print axioms CatLib.TwistedGradedVec.three_letters
#print axioms CatLib.TwistedGradedVec.alternating_no_abelian
#print axioms CatLib.TwistedGradedVec.symmetric_no_abelian
#print axioms CatLib.TwistedGradedVec.alternating
#print axioms CatLib.TwistedGradedVec.symmetric

-- Lemma 9.1 and the quaternionic orbit in Section 9.2.
#print axioms CatLib.GradedVec.Total.forgetUnit
#print axioms CatLib.GradedVec.Total.fiber
#print axioms CatLib.GradedVec.Total.inc_injective
#print axioms CatLib.GradedVec.Total.tensor_inc
#print axioms CatLib.GradedVec.Total.shift
#print axioms CatLib.GradedVec.Total.shift_tensor
#print axioms CatLib.GradedVec.Total.square
#print axioms CatLib.GradedVec.Total.separate_cosets
#print axioms CatLib.GradedVec.Total.separate_weights
#print axioms CatLib.GradedVec.Total.flip
#print axioms CatLib.GradedVec.Total.restricted
#print axioms CatLib.GradedVec.Total.recover
#print axioms CatLib.GradedVec.Total.involution_bound
#print axioms CatLib.GradedVec.Total.sign_bound
#print axioms CatLib.QuaternionEight.abelian_cyclic
#print axioms CatLib.QuaternionEight.diagonal_trivial
#print axioms CatLib.QuaternionEight.singleton
#print axioms CatLib.QuaternionEight.parameters
#print axioms CatLib.Dihedral.exclude_center

-- Equation (41) and detection of dihedral multipliers.
#print axioms CatLib.ScalarCocycle.central_root
#print axioms CatLib.ScalarCocycle.lift_inversion
#print axioms CatLib.ScalarCocycle.lift_pair
#print axioms CatLib.InversionPair.dihedral
#print axioms CatLib.InversionPair.quaternion
#print axioms CatLib.ScalarCocycle.quaternion
#print axioms CatLib.ScalarCocycle.dihedral
#print axioms CatLib.QuaternionEight.ker_action
#print axioms CatLib.QuaternionEight.onto
#print axioms CatLib.QuaternionEight.outerEquiv
#print axioms CatLib.QuaternionEight.symmetric

-- Lemma 9.2 and the stabilizer parameters of the square.
#print axioms CatLib.ScalarCocycle.Detects.card
#print axioms CatLib.ScalarCocycle.restriction_apply
#print axioms CatLib.ScalarCocycle.Detects.restrict
#print axioms CatLib.ScalarCocycle.Detects.bijective
#print axioms CatLib.Dihedral.signCocycle
#print axioms CatLib.Dihedral.detects_pair
#print axioms CatLib.Dihedral.klein
#print axioms CatLib.Dihedral.kleinEquiv
#print axioms CatLib.Dihedral.outer_cases
#print axioms CatLib.Dihedral.translation_outer
#print axioms CatLib.Dihedral.card_outer_four

-- The four Klein points, Lemma 9.1 and equation (40).
#print axioms CatLib.TwistedGradedVec.TwoFactors.Projection.law
#print axioms CatLib.TwistedGradedVec.TwoFactors.Projection.admissible
#print axioms CatLib.TwistedGradedVec.TwoFactors.Projection.realize
#print axioms CatLib.DoubleTriple.Alternating.ext_two
#print axioms CatLib.TwistedGradedVec.Grassmannian.label
#print axioms CatLib.TwistedGradedVec.Grassmannian.injective
#print axioms CatLib.TwistedGradedVec.Grassmannian.induce
#print axioms CatLib.TwistedGradedVec.Grassmannian.fixed_cyclic
#print axioms CatLib.TwistedGradedVec.Grassmannian.Klein.point
#print axioms CatLib.TwistedGradedVec.Grassmannian.Klein.toggle
#print axioms CatLib.TwistedGradedVec.Grassmannian.Klein.two
#print axioms CatLib.TwistedGradedVec.Grassmannian.Klein.move
#print axioms CatLib.TwistedGradedVec.Grassmannian.stab_card
#print axioms CatLib.TwistedGradedVec.Grassmannian.stab_exponent
#print axioms CatLib.Octahedral.Frame.six
#print axioms CatLib.Octahedral.Frame.order
#print axioms CatLib.Octahedral.Frame.no_two
#print axioms CatLib.Octahedral.Frame.no_three
#print axioms CatLib.Octahedral.Frame.four
#print axioms CatLib.Octahedral.Frame.faithful_sylow
#print axioms CatLib.Octahedral.Frame.symmetric
#print axioms CatLib.Dihedral.supports
#print axioms CatLib.Dihedral.square_supports
#print axioms CatLib.Dihedral.exists_even
#print axioms CatLib.Dihedral.exists_rotation
#print axioms CatLib.Dihedral.rotation_fixed
#print axioms CatLib.Dihedral.square_move
#print axioms CatLib.Dihedral.square_free
#print axioms CatLib.Dihedral.square_frame
#print axioms CatLib.Dihedral.six_points
#print axioms CatLib.Dihedral.square_symmetric

-- Equations (35) and (36) on four letters.
#print axioms CatLib.ScalarCocycle.Transfer.commutator
#print axioms CatLib.FourLetters.Frame.unique
#print axioms CatLib.FourLetters.Frame.complement
#print axioms CatLib.FourLetters.symm_detects
#print axioms CatLib.FourLetters.alt_detects
#print axioms CatLib.FourLetters.symm_outer
#print axioms CatLib.FourLetters.alt_outer
#print axioms CatLib.FourLetters.Triangle.dihedral
#print axioms CatLib.TwistedGradedVec.Grassmannian.triangle
#print axioms CatLib.TwistedGradedVec.Grassmannian.three_points
#print axioms CatLib.TwistedGradedVec.Grassmannian.symmetric_four
#print axioms CatLib.TwistedGradedVec.Grassmannian.alternating_four
