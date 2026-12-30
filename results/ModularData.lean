/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-10 18:16:56 +08:00
-/
module

public import CatLib.FusionCategory.Center.Verlinde
public import CatLib.Models.GradedVec.Twist.DoubleGauss
public import CatLib.Modular.Categorification
public import CatLib.Modular.JointIdeal
public import CatLib.Modular.RealizationUniverses
public import CatLib.Modular.DatumIdeal
public import CatLib.Modular.DatumLifts
public import CatLib.Modular.ActionCoprime
public import CatLib.Modular.ActionEquations
public import CatLib.Modular.LiftCoordinates
public import CatLib.FusionCategory.Grothendieck.MarkingEquations
public import CatLib.Modular.MignardSchauenburg
public import CatLib.Modular.ComplexHopfLink
public import CatLib.Modular.EncirclingProjector
public import CatLib.Modular.LatticeCharacter
public import CatLib.Modular.AffineCharacters
public import CatLib.Models.SlTwo.WeylString
public import CatLib.Modular.OrientedVerlinde
public import CatLib.Modular.Invariant
public import CatLib.Modular.ProjectiveCongruenceOver
public import CatLib.Modular.RibbonLevelField
public import CatLib.Modular.ReverseRibbonData
public import CatLib.Modular.CyclotomicRibbon
public import CatLib.Modular.FormalCodegree
public import CatLib.Modular.PremodularTwistBound
public import CatLib.Modular.RibbonTwistLevel
public import CatLib.Modular.VerlindeOver
public import CatLib.Modular.Verlinde
public import CatLib.Models.SlTwo.EvenFusion

/-! # Ribbon matrices, modular data and Verlinde formulas

The first section uses the positive Hopf link. Write `θᵢ` for the
twist on a simple object, `dᵢ` for its ribbon dimension and `N(i,j,m)`
for its tensor product multiplicities. The modular generator `T` acts
by the inverse twist in this convention.
-/

/-! ## Ribbon fusion categories over ℂ -/

-- The simple dimension `dᵢ` is the pivotal dimension of `i.rep` for the
-- pivot induced by the ribbon. The complex version specializes the field to ℂ.
#check CatLib.FusionCenter.ribbonSimpleDimensionOver
#check CatLib.FusionCenter.ribbonSimpleDimension

-- The ribbon trace of the identity on `i.rep` gives the same scalar.
#check CatLib.FusionCenter.ribbonTrace_id_eq_ribbonSimpleDimension

-- The twist acts by `θᵢ` on a simple object and by `Θ = diag(θᵢ)`
-- on the coordinate space of simple labels.
#check CatLib.FusionCenter.twistScalar_smul_id
#check CatLib.FusionCenter.ribbonTwistOperator

-- Balancing gives `θᵢ θⱼ S(i,j) = ∑ m, N(i,j,m) θₘ dₘ`.
-- For each column `a`, the ratios `S(i,a) / dₐ` multiply as fusion characters.
#check CatLib.FusionCenter.sMatrix_balancing_sum
#check CatLib.FusionCenter.sMatrix_product

-- For the Gauss sum `g = ∑ i, θᵢ dᵢ²`, the unnormalized matrix
-- satisfies `S Θ⁻¹ S = conj(g) · Θ S Θ`.
#check CatLib.FusionCenter.ribbonGaussSum
#check CatLib.FusionCenter.sMatrix_inverseTwist_sMatrix

/-! ## Bakalov–Kirillov orientation

Dualizing the first label in the Hopf link pairs the resulting matrix
with the positive twist. The cubic relation over ℂ holds even before
assuming modularity.
-/

#check CatLib.FusionCenter.hopfLink_twist_cube_complex
#check CatLib.FusionCenter.dimension_encircling_pair

-- Under modularity the normalized matrices give an SL₂(ℤ) action.
-- The anomaly has finite multiplicative order.
#check CatLib.FusionCenter.normalized_hopfLink_relations
#check CatLib.FusionCenter.exists_oriented_modular_representation
#check CatLib.FusionCenter.anomaly_isOfFinOrder

-- The normalized columns give characters identifying the scalar extension
-- of the fusion ring with the algebra of functions on the simple labels.
#check CatLib.FusionCenter.hopfLinkEquiv
#check CatLib.FusionCenter.hopfLink_verlinde

/-! ## The Drinfeld center of a spherical fusion category -/

-- For the induced ribbon structure on `Z(C)`, the Gauss sum is
-- `D = dim(C)`. The matrix `s = S / D` is unitary and `(s T)³ = s²`.
#check CatLib.FusionCenter.centerGaussSum_eq_dimension

-- For twisted finite-group graded vector spaces both center Gauss sums
-- equal the order of the group.
#check CatLib.TwistedGradedVec.centerGaussSums
#check CatLib.FusionCenter.centerNormalizedS
#check CatLib.FusionCenter.centerNormalizedS_unitary
#check CatLib.FusionCenter.centerNormalizedS_mul_inverseTwist_cube

-- `CatLib.FusionCenter.center_verlinde`, indexed in `PointedAndGroupTheoretical`,
-- computes the actual multiplicities in `Z(C)` by
-- `N(i,j,m) = ∑ a, s(i,a) s(j,a) conj(s(m,a)) / (dₐ / D)`.

/-! ## Abstract modular data and their realization -/

-- A datum specifies matrices and an integral based ring of normalized rows.
-- A categorification additionally identifies its labels, products, `S` and
-- `T⁻¹` with simple objects, tensor products, Hopf links and twists in `C`.
#check CatLib.ModularDatum
#check CatLib.ModularDatum.Categorification
#check CatLib.ModularDatum.Categorification.modularFusionCategory

-- For the row ring, `S Nᵢ S⁻¹ = diag(S(i,a) / S(0,a))`.
-- Every normalized entry is an algebraic integer.
-- Inverting gives the Verlinde sum with the dual label `mᘁ` in the numerator
-- and global dimension `∑ a, S(0,a)²` as the overall divisor.
#check CatLib.ModularDatum.fusionMatrix_conjugation
#check CatLib.ModularDatum.normalizedEntry_isIntegral
#check CatLib.ModularDatum.verlinde
#check CatLib.ModularDatum.verlinde_normalized

/-! ## Recognizing and comparing realizations

Work over an algebraically closed field. In a fixed braided fusion category,
a numbering realizes the given datum exactly when the integer coefficients
agree and the monodromy and closed crossings give the prescribed scalars.
The criterion for raw matrices also checks invertibility and balancing.
The polynomial tests below remove the category and numbering quantifiers.
-/

#check CatLib.ModularDatum.categorification_iff_channels
#check CatLib.ModularDatum.markingEquiv
#check CatLib.ModularDatum.matrices_iff_channels
#check CatLib.ModularDatum.jointRealizable_iff_channels

-- The normalized associator on graded vector spaces determines the path
-- bases. Both hexagons identify braidings with invertible crossing symbols.
#check CatLib.FusionMultiplicity.Rules.Recoupling.braidingEquiv
#check CatLib.FusionMultiplicity.Rules.exists_braided_recoupling

-- On a fixed rigid model with a specified braiding and crossing matrices,
-- the twist and dimension test determines a unique ribbon over any field.
#check CatLib.FusionMultiplicity.Rules.RigidForm.existsUnique_ribbon_iff

-- Fixed slot counts and duality allow singular S and arbitrary characteristic.
-- Check dual invariance, balancing and properness of a single ideal.
#check CatLib.FusionMultiplicity.Rules.realizesMatrices_iff_symbols
#check CatLib.FusionMultiplicity.Rules.realizesMatrices_iff_proper

-- An abstract datum supplies the slot counts and all scalar compatibility
-- checks. The resulting finitely generated ideal uses only F, G, R, invR.
#check CatLib.ModularDatum.realizable_iff_symbols
#check CatLib.ModularDatum.realizationIdeal_fg
#check CatLib.ModularDatum.realizable_iff_proper
#check CatLib.ModularDatum.realizable_iff_proper_reindex

-- For raw S,T over any algebraically closed field, test invertibility
-- and search over finite slot rules and duality. No uniform bound on
-- the multiplicities is asserted.
#check CatLib.ModularDatum.JointIdealTest
#check CatLib.ModularDatum.jointRealizable_iff_proper
#check CatLib.ModularDatum.jointRealizable_iff_proper_reindex

-- Realizations can have any object universe. The Hom universe must
-- accommodate a copy of the ground field, and this condition suffices.
#check CatLib.ModularDatum.exists_in_universes_iff
#check CatLib.ModularDatum.JointRealizable.exists_in_universes_iff

-- The integral basis of normalized rows forces characteristic zero.
-- Every matrix symmetry preserves the integer products and acts freely
-- and transitively on the markings of a fixed ribbon realization.
#check CatLib.ModularDatum.charZero
#check CatLib.ModularDatum.coeff_of_entries
#check CatLib.ModularDatum.Categorification.ribbonFiberEquiv
-- For raw scalar comparisons, unequal multiplicities obstruct all lifts.
#check CatLib.ModularDataEquiv.liftIdeal_eq_top_of_multiplicity_ne
#check CatLib.ModularDatum.Categorification.comparison_iff_proper
#check CatLib.ModularDatum.Categorification.equivalent_iff_proper
#check CatLib.ModularDatum.Categorification.proper_iff_coset

/-! ## Lifting a label permutation

The comparison fixes the tensor unit and preserves the Hopf links and
twists. No positivity or nondegeneracy is required. Choose a linear
equivalence inducing the permutation. Its tensorator and inverse vary
in a finite-dimensional vector space. Their two inverse identities,
associativity and preservation of crossings give polynomial equations.
A lift exists exactly when the ideal of scalar components is proper.
-/

#check CatLib.ModularDataEquiv.lifts_iff_zero
#check CatLib.ModularDataEquiv.lifts_iff_proper
#check CatLib.ModularDataEquiv.lifts_iff_liftIdeal

-- Simple pairs and triples give the same ideal. The coordinate version
-- takes a finite basis of the test space and uses its dual basis.
#check CatLib.ModularDataEquiv.lifts_iff_on_simples
#check CatLib.ModularDataEquiv.lifts_iff_coordinates
#check CatLib.DavydovYetter.braidedIdeal_eq_tests
#check CatLib.DavydovYetter.braidedTensoratorIdeal_eq
#check CatLib.FusionTable.Realization.tensor_iff_proper
#check CatLib.FusionTable.BraidedRealization.braided_iff_proper
#check CatLib.FusionTable.RibbonRealization.ribbon_iff_proper

-- Gauge classes of solutions give isomorphism classes of lifts.
-- A nonempty fibre is a torsor for the label-fixing braided
-- autoequivalences of the target. Finiteness here uses characteristic zero.
#check CatLib.ModularDataEquiv.solutionEquiv
#check CatLib.ModularDataEquiv.classOfSolution_eq_iff_proper
#check CatLib.ModularDataEquiv.kernelEquiv
#check CatLib.ModularDataEquiv.unique_lift_iff
#check CatLib.ModularDataEquiv.finite_liftClass
#check CatLib.RibbonStructure.autoToData_injective_iff_gauge
#check CatLib.RibbonStructure.autoToData_surjective_iff

/-! ## Lifting a group of permutations

After pointwise lifting, multiplicativity on classes asks for a splitting.
Equivalently, choose one solution for each group element. For each pair
the composite and the solution chosen for the product must pass the gauge
ideal test. Testing left multiplication by generators and the identity
suffices. The same solutions must be used in every test.

For abelian kernel the splitting problem has a degree-two obstruction.
Each splitting has a degree-three obstruction to coherence, with
coefficients in tensor automorphisms of the identity. Its value
survives kernel conjugacy.
For a fixed unobstructed splitting the isomorphism classes of coherent
actions form a torsor for degree-two cohomology with those coefficients.
The cohomology statements place the group in the maximum of the object
and morphism universes.
-/

#check CatLib.ModularDataEquiv.pointwise_iff_generators
#check CatLib.ModularDataEquiv.productIdeals_iff_generators
#check CatLib.ModularDataEquiv.classLift_iff_equations
#check CatLib.ModularDataEquiv.classLiftOfSolutions_eq_iff
#check CatLib.ModularDataEquiv.actionLifts_iff_equations
#check CatLib.ModularDataEquiv.classLift_iff_splitting
#check CatLib.ModularDataEquiv.actionObstruction₂_eq_zero_iff
#check CatLib.ModularDataEquiv.actionObstruction₃_conjugate
#check CatLib.ModularDataEquiv.actionLifts_iff_zero_mem
#check CatLib.ModularDataEquiv.actionLifts_iff_h1
#check CatLib.ModularDataEquiv.coherentClassesEquiv
#check CatLib.ModularDataEquiv.actionCoordinates_add
#check CatLib.ModularDataEquiv.actionLifts_iff_pointwise_of_coprime

/-! ## Lattice characters and Weyl strings -/

-- Dualizing the coroot lattice twice identifies the annihilator in
-- the level quotient. Character orthogonality then evaluates the sum.
#check CatLib.levelPairing_annihilator
#check CatLib.levelPairingCharacter_sum

-- In arbitrary rank, invariant weight polynomials separate the affine orbits.
-- The ratio of Weyl alternants transforms by the shifted Weyl sign.
#check CatLib.evalWeight_eq_iff_affineOrbit
#check CatLib.shiftedDimension_affine

-- Below the root order the rank-one string is irreducible, and the
-- Cartan trace on a string of length n+1 is the quantum integer [n+1].
#check CatLib.SlTwo.weylString_invariantSubspaces
#check CatLib.SlTwo.weylString_trace

/-! ## The affine sl₂ tables at every level

The reader `results.SlTwo` connects these formulas to `SU2 k` and its unitary
model. In particular `SU2.normalizedS_eq` identifies the unitary sine matrix
with the rescaled categorical trace of the double braiding.
-/

-- Labels are `0, …, k`. A triple contributes once precisely for even perimeter
-- at most `2k` and the triangle inequalities. The sine matrix and Casimir
-- twists give the Verlinde and balancing identities for this rule.
#check CatLib.SlTwo.fusion_eq_one_iff
#check CatLib.SlTwo.sineMatrix_def
#check CatLib.SlTwo.twist_def
#check CatLib.SlTwo.verlinde
#check CatLib.SlTwo.balancing

-- The table has `FPdim(j) = sin(π(j+1)/(k+2)) / sin(π/(k+2))`.
-- At odd level the even labels contribute half the global FP dimension.
#check CatLib.SlTwo.table_laws
#check CatLib.SlTwo.fpDim_eq
#check CatLib.SlTwo.evenTable_globalFPDim

/-! ## How much of a modular category can S and T recover? -/

#check CatLib.SMatrixEquiv.unit_of_positive
#check CatLib.SMatrixEquiv.rules
#check CatLib.SMatrixEquiv.centralizer
#check CatLib.TwistedDouble.LabelDataEquiv.rep
#check CatLib.TwistedDouble.LabelDataEquiv.multiplicity
#check CatLib.MignardSchauenburg.exists_order55
#check CatLib.MignardSchauenburg.exists_family

/-! ## Categorical Verlinde formulas over an algebraically closed field -/

-- The columns of each fusion matrix index the input simple. The Hopf-link
-- rows give all eigenvalues with their algebraic multiplicities.
#check CatLib.FusionCenter.fusionMatrix_charpoly_over
#check CatLib.FusionCenter.fusionMatrix_spectrum_over
#check CatLib.FusionCenter.hopfLinkCharacterOver_injective_of_isModular
#check CatLib.FusionCenter.categorical_verlinde_normalized_over


/-! ## Twist orders, cyclotomic fields and the projective action -/

#check CatLib.FusionCenter.andersonMooreVafa_twists
#check CatLib.FusionCenter.premodular_twistPeriod_divides_five_halves
#check CatLib.FusionCenter.normalized_modular_unitary
#check CatLib.FusionCenter.projectiveTranslationOrder
#check CatLib.FusionCenter.ribbon_projective_gamma_le_ker_iff_twists
#check CatLib.FusionCenter.ribbon_projective_range_finite_over
#check CatLib.FusionCenter.exists_ribbon_projective_congruence_over
#check CatLib.FusionCenter.exists_cyclotomic_projective_representation
#check CatLib.FusionCenter.sMatrix_mem_levelField
#check CatLib.FusionCenter.centerLevel_data
#check CatLib.FusionCenter.ribbonData_cyclotomic
#check CatLib.FusionCenter.gaussSums_cyclotomic
#check CatLib.FusionCenter.gaussSum_ratio_torsion
#check CatLib.FusionCenter.integerGaussSumOver_mem_levelField
#check CatLib.FusionCenter.integerGaussSumOver_mem_centerLevelField
#check CatLib.FusionCenter.map_integerGaussSumOver_neg
#check CatLib.FusionCenter.reverseRibbon_integerGaussSumOver
#check CatLib.FusionCenter.reverseRibbon_level

#check CatLib.IsModularInvariant.reindex_iff
#check CatLib.IsModularInvariant.scale_iff
#check CatLib.FusionCenter.modularDatumOfRibbon_invariant_iff
#check CatLib.FusionCenter.ribbon_invariant_parity
