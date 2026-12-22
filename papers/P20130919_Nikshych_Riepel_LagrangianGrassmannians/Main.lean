/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-18 02:08:32 +08:00
-/
module

public import CatLib.FusionCategory.Center.InductionHom
public import CatLib.FusionCategory.Center.GrassmannianMorita
public import CatLib.TensorCategory.Center.MoritaInverse
public import CatLib.TensorCategory.Center.InverseCriterion
public import CatLib.TensorCategory.Module.Orbit.Lines
public import CatLib.GroupTheory.Bitransitive
public import CatLib.FusionCategory.Pointed.Bitransitive.Stabilizer
public import CatLib.FusionCategory.Pointed.Bitransitive.TwoFactors
public import CatLib.FusionCategory.Pointed.Bitransitive.Reverse
public import CatLib.FusionCategory.Pointed.Bitransitive.Direction
public import CatLib.FusionCategory.Pointed.CyclicOrbit.Complement
public import CatLib.FusionCategory.Pointed.CyclicOrbit.Odd
public import CatLib.FusionCategory.Pointed.CyclicOrbit.Dihedral
public import CatLib.FusionCategory.Pointed.CyclicOrbit.PrimePower
public import CatLib.FusionCategory.Pointed.CyclicOrbit.PrimePairGroup
public import CatLib.FusionCategory.Pointed.CyclicOrbit.Restriction
public import CatLib.FusionCategory.Pointed.Classical.Permutation
public import CatLib.FusionCategory.Pointed.Classical.Singleton
public import CatLib.FusionCategory.Pointed.Classical.Quaternion
public import CatLib.GroupTheory.OrderEight.DihedralOuter
public import CatLib.FusionCategory.Pointed.Classical.Square
public import CatLib.FusionCategory.Pointed.Classical.FourLetters

/-! # Categorical Lagrangian Grassmannians and Brauer-Picard groups of pointed fusion categories

Dmitri Nikshych and Brianna Riepel, [arXiv:1309.5026v2](https://arxiv.org/abs/1309.5026v2).
-/

open CatLib CatLib.TwistedGradedVec CatLib.FusionCenter

-- Proposition 4.1 and the description of tensor autoequivalences.
#check ScalarCocycle.classes_eq_iff
#check ScalarCocycle.classes_surjective
#check ScalarCocycle.pull_inner
#check ScalarCocycle.outerAction_apply
#check scalarAuto_tensor
#check scalarAuto_comp
#check scalarAuto_congr
#check isAssociatorGauge_of_lineScalars
#check lineScalars_tensor
#check changeTwist_scalar
#check exists_scalarAuto
#check scalarAuto_degree_eq
#check realizeAut_bijective
#check tensorAutEquiv

-- Proposition 6.5 on the kernel of induction.
#check RegularTransport.projection
#check RegularTransport.multiply_apply
#check KernelTest.coeff_mul
#check KernelTest.necessary
#check innerTransport
#check inductionClass_mul
#check inductionClass_eq_one_iff

-- Induction, Remark 6.6 and Lemma 6.10.
#check freeInduction_monoidal
#check descend_of_algebra
#check monoidallyIsomorphic_of_forget
#check isInduced_iff
#check canonicalIso
#check induction_image
#check induce_eq_iff
#check induce_comp
#check induce_eq_one_iff
#check induce_id
#check induce_injective
#check mem_stabilizer_iff_induced
#check inductionHom
#check inductionHom_apply
#check inductionHom_ker
#check inductionHom_range

-- Remark 7.5. Detect the associator and remember the representation image.
#check module_count_lt_of_twist
#check morita_untwisted_iff
#check equivalent_of_morita_untwisted
#check CentralCondensation.exists_pointedCenter_with_multiplicities
#check HasIndependentAction.exists_marked_center_over
#check HasIndependentAction.exists_marked_center
#check Deequivariantization.functions_faithful
#check Deequivariantization.simple_image_iff_functions
#check Deequivariantization.marked_presentation
#check marked_untwisted_center

-- Equations (25)–(26), Proposition 7.6 and equation (31).
#check BraidedAutEquivClass.finite
#check BraidedAutEquivClass.smul_eq_iff
#check BraidedAutEquivClass.smul_eq_iff_simple
#check ClosedSimpleClasses.ribbonLagrangian_iff_tannakian
#check ClosedSimpleClasses.IsRibbonLagrangian.smul_over
#check ClosedSimpleClasses.IsRibbonLagrangian.smul
#check centerRibbon_perron
#check centerRibbon_positive
#check grassmannian
#check RepCopy
#check canonicalCopy
#check RepCopy.presentation
#check RepCopy.lagrangian
#check RepCopy.marked
#check RepCopy.smul
#check RepCopy.transitive
#check RepCopy.orbit
#check representationOrbit
#check representationOrbit_le
#check representationOrbit_pretransitive
#check RepCopy.stabilizer_index
#check RepCopy.order

-- The canonical algebra and the geometric part of Corollary 7.8.
#check fullSupport_bot_of_unitMultiplicity
#check regularLagrangian_unique
#check canonicalMultiplicity
#check canonicalCopy_multiplicity
#check canonicalCopy_algebra
#check canonicalCopy_support
#check mem_stabilizer_iff
#check grassmannian_subsingleton
#check stabilizer_eq_top

-- Corollary 6.9, equation (30), Corollaries 7.7 and 7.8.
#check mem_stabilizer_iff_parameters
#check secondInduction_apply
#check outerInduction_apply
#check induction_conj
#check parameterAction_injective
#check range_parameterAction
#check stabilizerEquiv
#check stabilizerEquiv_apply
#check centerAut_order
#check centerAutEquiv

-- Example 6.11 and Proposition 7.11.
#check induced_crossing
#check induced_transport
#check ActsBy.induce
#check induction_action

-- Theorem 6.2 and Corollaries 7.7–7.8 on exact Morita classes.
#check MoritaClasses.leftToRight
#check MoritaClasses.leftToRight_mk
#check MoritaClasses.leftToRight_product
#check TwistedGradedVec.brauerPicard_order
#check TwistedGradedVec.brauerPicardEquiv
#check stabilizerBimodule
#check stabilizerBimodule_injective
#check mem_stabilizerBimodule_iff

-- Theorem 6.2, existence of the relative products and inverses.
#check CatLib.MoritaModule.exists_product
#check CatLib.MoritaClasses.mul_eq_iff_product
#check CatLib.MoritaModule.exists_inverse
#check CatLib.MoritaModule.inv_eq_iff

-- Theorem 6.2, multiplication and inversion for the given bimodules.
#check CatLib.BimoduleCategory.recovered_bimodule
#check CatLib.BimoduleCategory.dualTranslations_iff
#check CatLib.BimoduleCategory.exists_product
#check CatLib.BimoduleCategory.mul_eq_iff_product
#check CatLib.BimoduleCategory.inv_eq_iff

-- The module isomorphism test used in the stabilizer calculation.
#check CatLib.ModuleFunctor.Returns.naturality
#check CatLib.ModuleFunctor.Returns.extend
#check CatLib.ModuleFunctor.Returns.iso
#check CatLib.ModuleFunctor.isomorphic_iff_returns
#check CatLib.ModuleFunctor.dense_of_orbit
#check CatLib.ModuleFunctor.returns_iff_stabilizer

-- Proposition 5.2, group conditions.
#check CatLib.Bitransitive.row
#check CatLib.Bitransitive.col
#check CatLib.Bitransitive.abelian
#check CatLib.Bitransitive.admissible_iff

-- The translation kernel at a simple base point.
#check CatLib.BimoduleCategory.trivial_translation_iff
#check CatLib.BimoduleCategory.transitive_of_equivalence
#check CatLib.BimoduleCategory.pointed_kernel_iff
#check CatLib.TwistedGradedVec.line_orbit_iff
#check CatLib.TwistedGradedVec.translation_line_iff
#check CatLib.TwistedGradedVec.translation_kernel_iff

-- Nikshych–Riepel, Lemma 5.1 and Proposition 5.2.
#check CatLib.GradedVec.Interchange.swap
#check CatLib.TwistedGradedVec.axes_exist
#check CatLib.TwistedGradedVec.Axes.bimodule
#check CatLib.TwistedGradedVec.Axes.lineator
#check CatLib.RightModules.element_square
#check CatLib.TwistedGradedVec.SubgroupDatum.square_iff
#check CatLib.TwistedGradedVec.SubgroupDatum.return_iff
#check CatLib.TwistedGradedVec.SubgroupDatum.left_transitive_iff
#check CatLib.TwistedGradedVec.SubgroupDatum.translation_trivial_iff
#check CatLib.TwistedGradedVec.SubgroupDatum.dual_iff_admissible
#check CatLib.TwistedGradedVec.TwoFactors.exists_axes
#check CatLib.TwistedGradedVec.TwoFactors.invertible_iff

-- Inversion of degrees with the plain tensor flip.
#check CatLib.GradedVec.Reverse.tensor_apply
#check CatLib.GradedVec.Reverse.swap
#check CatLib.GradedVec.Reverse.assoc
#check CatLib.TwistedGradedVec.inversion
#check CatLib.TwistedGradedVec.inversionLine
#check CatLib.TwistedGradedVec.axes
#check CatLib.TwistedGradedVec.TwoFactors.standard

-- Equation (33), preimage formula and obstruction for the image.
#check CatLib.CentralTranslationComparison.project
#check CatLib.CentralTranslationComparison.separating
#check CatLib.CentralReturn.crossing
#check CatLib.MoritaModule.separating
#check CatLib.MoritaModule.right_stabilizer
#check CatLib.TwistedGradedVec.canonical_sum
#check CatLib.TwistedGradedVec.Axes.crossing
#check CatLib.TwistedGradedVec.Axes.push_plain
#check CatLib.TwistedGradedVec.Axes.act_plain
#check CatLib.TwistedGradedVec.SubgroupDatum.square_scaled_iff
#check CatLib.TwistedGradedVec.SubgroupDatum.square_scalar
#check CatLib.TwistedGradedVec.detect_line
#check CatLib.TwistedGradedVec.flux_returns
#check CatLib.TwistedGradedVec.SubgroupDatum.restricted_transport
#check CatLib.TwistedGradedVec.TwoFactors.equivalence
#check CatLib.TwistedGradedVec.TwoFactors.model
#check CatLib.TwistedGradedVec.TwoFactors.preimage
#check CatLib.TwistedGradedVec.TwoFactors.image_flux
#check CatLib.TwistedGradedVec.TwoFactors.image_bound
#check CatLib.TwistedGradedVec.TwoFactors.Klein.admissible
#check CatLib.TwistedGradedVec.TwoFactors.Klein.different
#check CatLib.TwistedGradedVec.TwoFactors.Klein.counterexample

-- Intersection dimensions and the cyclic case of Lemma 11.5.
#check CatLib.DoubleTriple.Alternating.cyclic
#check CatLib.DoubleTriple.diagonal_alternating
#check CatLib.DoubleTriple.Alternating.eq_diagonal
#check CatLib.DoubleTriple.diagonal_intersection
#check CatLib.DoubleTriple.diagonal_intersection_dim
#check CatLib.BraidedAutEquivClass.fpDim_smul_inf
#check CatLib.TwistedGradedVec.canonical_diagonal
#check CatLib.TwistedGradedVec.diagonal_image
#check CatLib.TwistedGradedVec.complementary_supports
#check CatLib.TwistedGradedVec.orbit_square

-- Proposition 11.3 and the size of the distinguished orbit.
#check CatLib.TwistedGradedVec.TwoFactors.graph_admissible
#check CatLib.TwistedGradedVec.TwoFactors.Affine.law_cocycle
#check CatLib.TwistedGradedVec.TwoFactors.Affine.admissible
#check CatLib.TwistedGradedVec.TwoFactors.Affine.character
#check CatLib.TwistedGradedVec.TwoFactors.realize
#check CatLib.Dihedral.maximal
#check CatLib.Dihedral.detects
#check CatLib.Dihedral.rotor_card
#check CatLib.Dihedral.complement_iff
#check CatLib.Dihedral.Unitary.bijective
#check CatLib.Dihedral.Unitary.card
#check CatLib.Dihedral.dual_scale
#check CatLib.Dihedral.realize
#check CatLib.Dihedral.point_injective
#check CatLib.Dihedral.point_surjective
#check CatLib.Dihedral.distinguished
#check CatLib.Dihedral.orbit_card

-- Odd dihedral groups, Lemma 11.1, Corollary 11.2 and Remark 11.4 through Corollary 11.6.
#check CatLib.ScalarCocycle.monomial
#check CatLib.ScalarCocycle.pow_index
#check CatLib.ScalarCocycle.cyclic
#check CatLib.ScalarCocycle.cyclic_index
#check CatLib.ScalarCocycle.coprime_indices
#check CatLib.SquareAction.elementary
#check CatLib.SquareAction.squares
#check CatLib.SquareAction.regular
#check CatLib.SquareAction.kernel
#check CatLib.SquareAction.image
#check CatLib.TwistedGradedVec.outerStabilizer
#check CatLib.TwistedGradedVec.cyclic_kernel
#check CatLib.TwistedGradedVec.cyclic_image
#check CatLib.TwistedGradedVec.cyclic_sequence
#check CatLib.Dihedral.ker_project
#check CatLib.Dihedral.surjective
#check CatLib.Dihedral.outerEquiv
#check CatLib.Dihedral.multiplier
#check CatLib.Dihedral.stabilizer
#check CatLib.Dihedral.kernel
#check CatLib.Dihedral.image
#check CatLib.Dihedral.exact_sequence

-- Remark 11.7 and the primitive weight test for a swap of Lagrangians.
#check CatLib.LinkEigen.swap
#check CatLib.LinkEigen.iso
#check CatLib.LinkEigen.map
#check CatLib.TwistedGradedVec.Weight.link
#check CatLib.TwistedGradedVec.weight_of_link
#check CatLib.TwistedGradedVec.Weight.generates
#check CatLib.TwistedGradedVec.Weight.at_generator
#check CatLib.TwistedGradedVec.Weight.conj
#check CatLib.TwistedGradedVec.HasFlux.conjugate
#check CatLib.TwistedGradedVec.class_sum_scalar
#check CatLib.TwistedGradedVec.Weight.power_sums
#check CatLib.TwistedGradedVec.Weight.conjugate
#check CatLib.TwistedGradedVec.regular_weight
#check CatLib.TwistedGradedVec.simple_flux
#check CatLib.TwistedGradedVec.diagonal_test
#check CatLib.TwistedGradedVec.square_flux
#check CatLib.TwistedGradedVec.swap_conjugate
#check CatLib.TwistedGradedVec.swap_involution
#check CatLib.TwistedGradedVec.reflection
#check CatLib.GeneralizedDihedral.exists_iso
#check CatLib.Dihedral.inner
#check CatLib.Dihedral.index_two
#check CatLib.Dihedral.outside
#check CatLib.Dihedral.prime_power

-- Nonabelian groups of order pq, Lemmas 10.1 and 10.2 and equation (44).
#check CatLib.Dihedral.cyclic
#check CatLib.PrimeProduct.exists_frame
#check CatLib.PrimeProduct.Frame.generates
#check CatLib.PrimeProduct.Frame.parts
#check CatLib.PrimeProduct.Frame.faithful
#check CatLib.PrimeProduct.Frame.maximal
#check CatLib.PrimeProduct.Frame.inner
#check CatLib.PrimeProduct.Frame.outerEquiv
#check CatLib.PrimeProduct.Frame.outerCyclic
#check CatLib.PrimeProduct.Frame.dual
#check CatLib.PrimeProduct.Frame.realize
#check CatLib.PrimeProduct.Frame.points
#check CatLib.PrimeProduct.Frame.index_two
#check CatLib.PrimeProduct.Frame.multiplier
#check CatLib.PrimeProduct.Frame.outside
#check CatLib.PrimeProduct.outer
#check CatLib.PrimeProduct.orbit_size
#check CatLib.PrimeProduct.involution
#check CatLib.PrimeProduct.dihedral

-- Failure of the restriction claimed in the proof of Lemma 10.2 for odd p.
#check CatLib.ScalarCocycle.along_inner
#check CatLib.ScalarCocycle.along_power
#check CatLib.PrimeProduct.Frame.pair_injective
#check CatLib.PrimeProduct.Frame.generated
#check CatLib.PrimeProduct.Frame.power
#check CatLib.PrimeProduct.Frame.scale_ne
#check CatLib.PrimeProduct.Frame.restriction_zero
#check CatLib.PrimeProduct.Frame.not_surjective

-- Equation (34) and the reduction in Remark 8.2.
#check CatLib.TwistedGradedVec.three_letters
#check CatLib.TwistedGradedVec.alternating_no_abelian
#check CatLib.TwistedGradedVec.symmetric_no_abelian
#check CatLib.TwistedGradedVec.alternating
#check CatLib.TwistedGradedVec.symmetric

-- Lemma 9.1 and the quaternionic orbit in Section 9.2.
#check CatLib.GradedVec.Total.forgetUnit
#check CatLib.GradedVec.Total.fiber
#check CatLib.GradedVec.Total.inc_injective
#check CatLib.GradedVec.Total.tensor_inc
#check CatLib.GradedVec.Total.shift
#check CatLib.GradedVec.Total.shift_tensor
#check CatLib.GradedVec.Total.square
#check CatLib.GradedVec.Total.separate_cosets
#check CatLib.GradedVec.Total.separate_weights
#check CatLib.GradedVec.Total.flip
#check CatLib.GradedVec.Total.restricted
#check CatLib.GradedVec.Total.recover
#check CatLib.GradedVec.Total.involution_bound
#check CatLib.GradedVec.Total.sign_bound
#check CatLib.QuaternionEight.abelian_cyclic
#check CatLib.QuaternionEight.diagonal_trivial
#check CatLib.QuaternionEight.singleton
#check CatLib.QuaternionEight.parameters
#check CatLib.Dihedral.exclude_center

-- Equation (41) and detection of dihedral multipliers.
#check CatLib.ScalarCocycle.central_root
#check CatLib.ScalarCocycle.lift_inversion
#check CatLib.ScalarCocycle.lift_pair
#check CatLib.InversionPair.dihedral
#check CatLib.InversionPair.quaternion
#check CatLib.ScalarCocycle.quaternion
#check CatLib.ScalarCocycle.dihedral
#check CatLib.QuaternionEight.ker_action
#check CatLib.QuaternionEight.onto
#check CatLib.QuaternionEight.outerEquiv
#check CatLib.QuaternionEight.symmetric

-- Lemma 9.2 and the stabilizer parameters of the square.
#check CatLib.ScalarCocycle.Detects.card
#check CatLib.ScalarCocycle.restriction_apply
#check CatLib.ScalarCocycle.Detects.restrict
#check CatLib.ScalarCocycle.Detects.bijective
#check CatLib.Dihedral.signCocycle
#check CatLib.Dihedral.detects_pair
#check CatLib.Dihedral.klein
#check CatLib.Dihedral.kleinEquiv
#check CatLib.Dihedral.outer_cases
#check CatLib.Dihedral.translation_outer
#check CatLib.Dihedral.card_outer_four

-- The four Klein points, Lemma 9.1 and equation (40).
#check CatLib.TwistedGradedVec.TwoFactors.Projection.law
#check CatLib.TwistedGradedVec.TwoFactors.Projection.admissible
#check CatLib.TwistedGradedVec.TwoFactors.Projection.realize
#check CatLib.DoubleTriple.Alternating.ext_two
#check CatLib.TwistedGradedVec.Grassmannian.label
#check CatLib.TwistedGradedVec.Grassmannian.injective
#check CatLib.TwistedGradedVec.Grassmannian.induce
#check CatLib.TwistedGradedVec.Grassmannian.fixed_cyclic
#check CatLib.TwistedGradedVec.Grassmannian.Klein.point
#check CatLib.TwistedGradedVec.Grassmannian.Klein.toggle
#check CatLib.TwistedGradedVec.Grassmannian.Klein.two
#check CatLib.TwistedGradedVec.Grassmannian.Klein.move
#check CatLib.TwistedGradedVec.Grassmannian.stab_card
#check CatLib.TwistedGradedVec.Grassmannian.stab_exponent
#check CatLib.Octahedral.Frame.six
#check CatLib.Octahedral.Frame.order
#check CatLib.Octahedral.Frame.no_two
#check CatLib.Octahedral.Frame.no_three
#check CatLib.Octahedral.Frame.four
#check CatLib.Octahedral.Frame.faithful_sylow
#check CatLib.Octahedral.Frame.symmetric
#check CatLib.Dihedral.supports
#check CatLib.Dihedral.square_supports
#check CatLib.Dihedral.exists_even
#check CatLib.Dihedral.exists_rotation
#check CatLib.Dihedral.rotation_fixed
#check CatLib.Dihedral.square_move
#check CatLib.Dihedral.square_free
#check CatLib.Dihedral.square_frame
#check CatLib.Dihedral.six_points
#check CatLib.Dihedral.square_symmetric

-- Equations (35) and (36) on four letters.
#check CatLib.ScalarCocycle.Transfer.commutator
#check CatLib.FourLetters.Frame.unique
#check CatLib.FourLetters.Frame.complement
#check CatLib.FourLetters.symm_detects
#check CatLib.FourLetters.alt_detects
#check CatLib.FourLetters.symm_outer
#check CatLib.FourLetters.alt_outer
#check CatLib.FourLetters.Triangle.dihedral
#check CatLib.TwistedGradedVec.Grassmannian.triangle
#check CatLib.TwistedGradedVec.Grassmannian.three_points
#check CatLib.TwistedGradedVec.Grassmannian.symmetric_four
#check CatLib.TwistedGradedVec.Grassmannian.alternating_four
