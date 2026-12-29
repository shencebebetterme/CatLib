/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-06 19:14:56 +08:00
-/
module

public import CatLib.TensorCategory.Module.SeparableExt
public import CatLib.FusionCategory.Dimension.IntegralSubcategory
public import CatLib.Models.FiniteVectorSpaces.Growth
public import CatLib.Models.TambaraYamagami.Integrality
public import CatLib.CategoryTheory.Monoidal.SymmetricPower
public import CatLib.FusionCategory.Grading.WeakIntegrality
public import CatLib.Models.FiniteGroupRepresentations.PseudoUnitary
public import CatLib.TensorCategory.Tannaka.RegularAlgebra
public import CatLib.Models.FiniteGroupRepresentations.Isocategorical
public import CatLib.FusionCategory.Grading.MultifusionQuotient
public import CatLib.FusionCategory.GoodReduction.Dimension
public import CatLib.FusionCategory.Grothendieck.NearGroup
public import CatLib.FusionCategory.Center.IdentityAutBasic
public import CatLib.TensorCategory.Unitary.Basic
public import CatLib.Models.FiniteGroupRepresentations.TwistClassification
public import CatLib.TensorCategory.IntegralFiber.Reconstruction
public import CatLib.FusionCategory.Finiteness.NumberFieldTensorFunctor
public import CatLib.FusionCategory.Grading.WeakSubquotients
public import CatLib.FusionCategory.Symmetric.DimensionSignsOver
public import CatLib.TensorCategory.Tannaka.DeligneClassification
public import CatLib.FusionCategory.Finiteness.TensorFunctorForm
public import CatLib.FusionCategory.Grading.SolvableProducts
public import CatLib.FusionCategory.Grading.SolvableInvertible
public import CatLib.Models.FiniteGroupRepresentations.Solvable
public import CatLib.TensorCategory.Tannaka.TriangularClassification
public import CatLib.FusionCategory.Symmetric.EtaleSplitting
public import CatLib.FusionCategory.Symmetric.FullRank
public import CatLib.FusionCategory.Grading.FaithfulDeequivariantization
public import CatLib.FusionCategory.Grading.EquivariantExtension
public import CatLib.TensorCategory.SchurGrowth
public import CatLib.FusionCategory.Grading.CentralGrading
public import CatLib.FusionCategory.Grading.PrimeSquareTransfer
public import CatLib.FusionCategory.Witt.IntegralLagrangian
public import CatLib.HopfAlgebra.QuasiRep.PrimeCyclic
public import CatLib.HopfAlgebra.QuasiRep.GroupTheoreticalPrimePower
public import CatLib.FusionCategory.Symmetric.ScalarSplitting
public import CatLib.TensorCategory.Tannaka.SuperFiniteUniqueness
public import CatLib.TensorCategory.Tannaka.TensorGeneratedUniqueness
public import CatLib.FusionCategory.Dimension.BurnsideRibbon
public import CatLib.FusionCategory.SuperWitt.BurnsideTransfer
public import CatLib.FusionCategory.Grading.CategoricalBurnside
public import CatLib.HopfAlgebra.WittBialgebraLift
public import CatLib.HopfAlgebra.PassmanQuinn
public import CatLib.TensorCategory.Tannaka.SuperDescent
public import CatLib.RepresentationTheory.PartitionDiagram.DeligneRep
public import CatLib.RepresentationTheory.PartitionDiagram.Symmetry
public import CatLib.FusionCategory.GoodReduction.PointedLiftingTheorem
public import CatLib.FusionCategory.GoodReduction.LiftUniqueness
public import CatLib.HopfAlgebra.Lifting.DiagonalCommutator
public import CatLib.CategoryTheory.Monoidal.SchurTransport
public import CatLib.CategoryTheory.Monoidal.OddLine
public import CatLib.RepresentationTheory.PartitionDiagram.BraidedInterpolation
public import CatLib.HopfAlgebra.Lifting.EtingofGelaki
public import CatLib.FusionCategory.Symmetric.SimultaneousSplitting
public import CatLib.RepresentationTheory.PartitionDiagram.SimpleImages
public import CatLib.FusionCategory.Symmetric.FiniteSplitting
public import CatLib.RepresentationTheory.PartitionDiagram.Nonabelian
public import CatLib.RepresentationTheory.OrientedBrauer.Universal
public import CatLib.RepresentationTheory.OrientedBrauer.SignedUniversal
public import CatLib.FusionCategory.GoodReduction.FusionLift
public import CatLib.FusionCategory.Symmetric.SuperTarget
public import CatLib.RepresentationTheory.OrientedBrauer.Restriction
public import CatLib.FusionCategory.Symmetric.IndTarget
public import CatLib.RepresentationTheory.PartitionDiagram.Semisimple
public import CatLib.RepresentationTheory.OrientedBrauer.SuperEvaluation
public import CatLib.FusionCategory.GoodReduction.SplitLift
public import CatLib.FusionCategory.GoodReduction.NoLocalLift
public import CatLib.RepresentationTheory.PartitionDiagram.Classification
public import CatLib.RepresentationTheory.OrientedBrauer.Integral
public import CatLib.FusionCategory.Symmetric.GlobalSplitting
public import CatLib.RepresentationTheory.PartitionDiagram.PaddedImage
public import CatLib.RepresentationTheory.OrientedBrauer.MatchingBasis
public import CatLib.RepresentationTheory.PartitionDiagram.SpechtInterpolation
public import CatLib.RepresentationTheory.SpechtMultiplicity
public import CatLib.TensorCategory.Tannaka.MixedGeneric
public import CatLib.TensorCategory.Tannaka.SuperTensor
public import CatLib.RepresentationTheory.OrientedBrauer.Semisimple
public import CatLib.FusionCategory.Sphericalization.CyclotomicMultiplicity
public import CatLib.FusionCategory.Symmetric.DeligneEssentiallySmall
public import CatLib.Models.VerlindeTwo.QuantumRecoupling
public import CatLib.Models.VerlindeTwo.DividedIntertwining
public import CatLib.FusionCategory.Sphericalization.AlgebraicDescent
public import CatLib.FusionCategory.Sphericalization.CyclotomicBasis
public import CatLib.Models.VerlindeTwo.TiltingMonoidal
public import CatLib.FusionCategory.Finiteness.HopfNumberField
public import CatLib.FusionCategory.Finiteness.TensoratorDescent
public import CatLib.FusionCategory.Sphericalization.CyclotomicDescent
public import CatLib.FusionCategory.Center.InductionUnitCrossing
public import CatLib.FusionCategory.Grading.MoritaExtension
public import CatLib.FusionCategory.Symmetric.GroupTheoretical

public import CatLib.FusionCategory.Pointed.DiagonalQuotient
public import CatLib.FusionCategory.Grading.TwoPrimeSolvability
public import CatLib.Models.GradedVec.Twist.Solvable

public import CatLib.FusionCategory.Center.DualDimension
public import CatLib.FusionCategory.Center.IntrinsicDimensionSquare
public import CatLib.FusionCategory.Grading.PrimeDeequivariantization
public import CatLib.FusionCategory.Dimension.TwoPrimeInvertible

public import CatLib.FusionCategory.SuperWitt.TwoPrimeTannakian
public import CatLib.TensorCategory.SchurObstruction

public import CatLib.FusionCategory.Symmetric.FreeSummands

public import CatLib.FusionCategory.Grading.PrimePowerCenter

public import CatLib.FusionCategory.Sphericalization.Equivariantization
public import CatLib.FusionCategory.Grading.PrimePowerSolvability

public import CatLib.FusionCategory.SuperWitt.PointedFactorization
public import CatLib.FusionCategory.Dimension.TwoPrimeSimples

public import CatLib.FusionCategory.SuperWitt.OddDimension

public import CatLib.FusionCategory.Finiteness.MultifusionRealizations
public import CatLib.FusionCategory.Dimension.BurnsideSymmetric

public import CatLib.FusionCategory.Symmetric.TrivializingAlgebra

public import CatLib.FusionCategory.Grading.MaximalSymmetricGrading
public import CatLib.FusionCategory.Finiteness.IndecomposableCategorifications

public import CatLib.FusionCategory.Witt.OddLagrangian
public import CatLib.FusionCategory.Dimension.CoprimeLink

public import CatLib.FusionCategory.Witt.PointedCenterCriterion
public import CatLib.FusionCategory.Finiteness.DiagonalBlocks

public import CatLib.HopfAlgebra.PrimeDimensionClassification
public import CatLib.HopfAlgebra.PrimeSquareDimension
public import CatLib.FusionCategory.Grading.DimensionFourIsing
public import CatLib.FusionCategory.Center.MultifusionMaschke
public import CatLib.TensorCategory.Semisimple.MarkedGrothendieckRing

public import CatLib.FusionCategory.Grading.PrimePowerNilpotence
public import CatLib.FusionCategory.Dimension.UnitTrace

public import CatLib.FusionCategory.Center.MultifusionColumn
public import CatLib.TensorCategory.Tannaka.FiniteFreeTarget
public import CatLib.TensorCategory.Growth
public import CatLib.RepresentationTheory.PartitionDiagram.Gluing
public import CatLib.FusionCategory.Grading.PrimePowerComplex
public import CatLib.FusionCategory.SuperWitt.OddLineAction
public import CatLib.GroupTheory.PreMetricComplement

public import CatLib.FusionCategory.Symmetric.Dominant
public import CatLib.HopfAlgebra.PrimeDimension

public import CatLib.FusionCategory.Center.InductionBidualBlocks

public import CatLib.FusionCategory.Symmetric.OddDimension

public import CatLib.FusionCategory.Center.HopfBimoduleCrossing
public import CatLib.HopfAlgebra.LarsonRadfordInvolutive
public import CatLib.FusionCategory.Pointed.TrivialFormFiber

public import CatLib.FusionCategory.Symmetric.ExteriorPower
public import CatLib.FusionCategory.Symmetric.IntegerSpherical
public import CatLib.FusionCategory.Symmetric.ParityGrading
public import CatLib.Modular.SphericalClassEquation
public import CatLib.FusionCategory.Dimension.MoritaConsequences
public import CatLib.FusionCategory.Dimension.MoritaCategorical
public import CatLib.FusionCategory.Finiteness.FiberFunctors
public import CatLib.FusionCategory.Finiteness.ModuleCategories
public import CatLib.FusionCategory.Finiteness.SmallRank
public import CatLib.FusionCategory.GoodReduction.Pointed
public import CatLib.FusionCategory.Pointed.GroupTheoreticalPresentation
public import CatLib.FusionCategory.Rigidity.ConventionalComplex
public import CatLib.TensorCategory.Module.HochschildSeparable
public import CatLib.TensorCategory.Module.MultifusionOcneanu
public import CatLib.FusionCategory.Deformation.MultifusionAssociatorRigidity
public import CatLib.FusionCategory.Deformation.ModuleAction
public import CatLib.FusionCategory.Finiteness.FixedRankModules
public import CatLib.FusionCategory.Finiteness.MultifusionTargets
public import CatLib.FusionCategory.Finiteness.SemisimpleHopf
public import CatLib.FusionCategory.Center.EnvelopingInternalHom
public import CatLib.FusionCategory.Center.RationalSurjection
public import CatLib.FusionCategory.Sphericalization.CyclotomicTraces
public import CatLib.FusionCategory.Sphericalization.AbelianDimensionField
public import CatLib.FusionCategory.Sphericalization.PositivePivot
public import CatLib.FusionCategory.Symmetric.Deligne
public import CatLib.FusionCategory.Witt.Cancellation
public import CatLib.Modular.CategoricalVerlinde
public import CatLib.TensorCategory.Crossed.Nondegenerate

public import CatLib.FusionCategory.FusionCategoryIntegrality
public import CatLib.TensorCategory.Classification
public import CatLib.FusionCategory.Center.DimensionSquare
public import CatLib.FusionCategory.Center.FormalCodegreeFusion
public import CatLib.FusionCategory.Center.FormalCodegreeTrace
public import CatLib.RepresentationTheory.ClassOperators

namespace books.Etingof_Tensor_Categories

open CatLib

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

/-! ## Chapter 9. Fusion categories

Unless specified otherwise, the ground field is algebraically closed of
characteristic zero (pp. 1 and 275). Section 9.16 treats positive characteristic.
-/

section Chapter09

open CategoryTheory MonoidalCategory

/-! ### §9.1. Ocneanu rigidity (absence of deformations) -/

-- Proposition 9.1.1 · p. 275. A separable algebra object has vanishing positive Hochschild
-- cohomology. The splitting of multiplication contracts the bar complex for any coefficient
-- bimodule. In the book the splitting comes from the Frobenius coproduct followed by the
-- inverse of multiplication after comultiplication. In the book's contraction
-- identity here and in 9.1.3 the outgoing differential after lowering degree is dₙ₋₁.
#check MonadBar.contractingHomotopy
#check InternalHochschild.exists_primitive_of_separable
#check InternalHochschild.isZero_homology_of_separable
#check InternalHochschild.isZero_homology_of_frobenius

-- Remark 9.1.2 · p. 276. The alternative argument identifies Hochschild cohomology
-- with Ext from the regular bimodule to itself. The checks prove the vanishing
-- step. For separable A and B, first form right B-modules and then left A-objects
-- in that semisimple category. All bimodules are projective, so all positive Ext
-- groups vanish. The comparison with the Hochschild complex is separate.
#check Bimodule.actionModuleEquivalence
#check Bimodule.semisimple_of_separable
#check Bimodule.ext_subsingleton_of_separable

-- Theorem 9.1.3 · p. 276. The positive Davydov–Yetter cohomology of a multifusion category
-- over an algebraically closed field of characteristic zero vanishes. Its canonical algebra
-- is separable by 7.21.19. The comparison of complexes in 7.22.7 and the contraction in
-- 9.1.1 give the result. The regular action on the matrix Deligne model supplies the envelope
-- for a possibly decomposable unit.
#check InternalHochschild.multifusionRegularEnvelopingAction
#check InternalHochschild.multifusionCanonical_separable
#check InternalHochschild.ocneanu_multifusion

-- Theorem 9.1.4 · p. 276. Multifusion categorifications are formally rigid
-- and finite up to linear tensor equivalence at a fixed based ring. For an
-- indecomposable category a column recovers it as a module dual of a diagonal
-- fusion category. In the disconnected case the orthogonal factors have
-- strictly smaller rank. This also covers the zero category.
#check DavydovYetter.multifusion_range_d₂_eq_ker_d₃
#check DavydovYetter.FormalAssociator.multifusion_rigidity
#check BlockMorita.exists_dual_of_column
#check BlockMorita.finite_multifusion_of_bounds
#check Categorification.finite_multifusion_family
#check Categorification.finite_multifusion_categorifications

-- Theorem 9.1.5 · p. 277. Tensor functors between two multifusion categories are
-- formally rigid and have finitely many isomorphism classes. The split unit of
-- central induction gives averaging even when the source tensor unit decomposes.
#check FusionCenter.inductionUnit_split_of_multifusion
#check FusionCenter.injective_of_multifusion
#check DavydovYetter.tensor_formal_rigidity
#check DavydovYetter.tensor_infinitesimal_rigidity
#check finite_underlying_multifusion_tensorFunctors
#check finite_tensorFunctors_to_multifusion

-- Corollary 9.1.6 · p. 277. A finite semisimple module category over a multifusion
-- category is rigid. There are finitely many classes at fixed module rank, and
-- finitely many indecomposable classes without a rank bound. The marked module
-- multiplication tables and the rigidity of the corresponding actions give finiteness.
#check LinearAction.action_formal_rigidity
#check LinearAction.action_subsingleton_H2
#check SemisimpleModuleModel.finite_family_of_fixed_rank
#check SemisimpleModuleModel.finite_classes

-- Corollary 9.1.7 · p. 277. There are finitely many Hopf isomorphism classes of
-- semisimple Hopf algebras of a fixed dimension over an algebraically closed field of
-- characteristic zero. Bound the fusion tables, classify the possible fiber functors,
-- and recover the Hopf algebra. The quotient uses actual Hopf isomorphisms.
#check FiniteHopfAlgebra.finite_semisimple_family
#check FiniteHopfAlgebra.finite_semisimple_classes

-- Corollary 9.1.8 · p. 277. In characteristic zero a multifusion category
-- and a tensor functor between two such categories have structure matrices
-- over a common number field. Choose simple frames and specialize the open
-- gauge orbits for the associators and tensorator. Include both unitors,
-- their inverses and the functor unit. The framed categories give actual
-- forms and scalar-extension equivalences. For semisimple Hopf algebras use
-- the normalized integral and the finite list in 9.1.7 to specialize a basis.
#check PointedFusionCategory.exists_integral_form
#check ScalarDescent.exists_field_of_definition
#check Affine.exists_numberField_point
#check FusionMultiplicity.Rules.Recoupling.exists_numberField_gauge
#check Categorification.exists_numberField_form
#check FusionCategory.exists_numberField_form
#check MultifusionCategory.exists_numberField_coordinates
#check IsScalarExtension.equivalence
#check MultifusionCategory.exists_numberField_form
#check DavydovYetter.exists_numberField_tensorator
#check DavydovYetter.exists_numberField_tensorFunctor
#check DavydovYetter.exists_numberField_tensorFunctor_form
#check ScalarDescent.dense_specialization
#check ScalarDescent.generic_equivalent_specialization
#check ScalarDescent.exists_numberField_basis
#check ScalarDescent.exists_numberField_form

/-! ### §9.2. Induction to the center -/

-- Lemma 9.2.1 · p. 278. In the regular bimodule category the internal Hom of V and W is
-- the sum of X ⊠ (ᘁV ⊗ (ᘁX ⊗ W)) over simple classes X. The isomorphism is obtained
-- from the representing property, which is constructed on this sum for multifusion C.
#check InternalHochschild.envelopingInternalHomIso
#check InternalHochschild.multifusionEnvelopingInternalHom

-- Proposition 9.2.2 · p. 278. The right adjoint to central forgetting has underlying
-- object the direct sum of the conjugates (X ⊗ Y) ⊗ X* over the simple classes X.
#check FusionCenter.inductionAdjunction
#check FusionCenter.centralInductionObj
#check FusionCenter.inductionEnd

-- Transfer endomorphisms of the induced unit multiply with the fusion coefficients.
-- The transfer trace vanishes on a nonunit simple.
#check FusionCenter.transferEnd_fusion
#check FusionCenter.transferEnd_trace_nonunit

-- Remark 9.2.3 · p. 278. Induction of the unit gives an algebra in the center; its underlying
-- algebra is the sum of the matrix algebras X ⊗ X*.

-- Lemma 9.2.4 · p. 278. Applying the regular action to (7.55) gives the
-- half-braiding on I(𝟙). The rank-one functor corepresents evaluation followed by
-- Hom(𝟙,−). Semisimplicity of the center (9.3.2) identifies it with right induction
-- by comparing multiplicities. The two lineators then give (9.6), oriented as
-- Y ⊗ I(𝟙) → I(𝟙) ⊗ Y, the inverse of Mathlib's half-braiding.
#check HopfBimodule.unitHomAdjunction
#check HopfBimodule.unitRankOneHom
#check HopfBimodule.unitRankOne_multiplicity
#check HopfBimodule.unitRankOneCenterIso
#check HopfBimodule.unitRankOneBimoduleIso
#check HopfBimodule.sectionCrossing_natural
#check HopfBimodule.tensorCrossing_eq_map_ρ
#check HopfBimodule.tensorCrossing_regular
#check HopfBimodule.inductionUnitComparison
#check HopfBimodule.inductionUnit_crossing

-- Exercise 9.2.5 · p. 279. Identify the group of invertible subobjects of I(𝟙) with the tensor
-- automorphisms of the identity. The first step gives the unit a central structure using such
-- an automorphism.
#check TensorIdentityAut.centralUnit
#check TensorIdentityAut.centralUnit_crossing

/-! ### §9.3. Duality for fusion categories -/

-- Lemma 9.3.1 · p. 279. A natural isomorphism φ with the double dual gives the
-- prescribed central isomorphism I(1) ≅ I(1)**. Its diagonal block is the inverse
-- mate on the left dual tensored with φ on the right, followed by the bidual
-- tensorator. All off-diagonal entries vanish. A family on simple labels suffices.
#check FusionCenter.inductionUnit_bidualIso_of_naturalIso
#check FusionCenter.exists_inductionUnit_bidualIso

-- Theorem 9.3.2 · p. 279. The center of every fusion category over an algebraically
-- closed field of characteristic zero is fusion. The regular trace splits the central
-- induction unit because the paired global dimension is nonzero.
#check fusionCategory_center
#check FusionCenter.fusion_of_dimension_ne_zero

-- Corollary 9.3.3 · p. 279. The dual of a fusion category relative to a finite semisimple module
-- category is multifusion. With the finite semisimple module assumption, the composition tensor
-- and adjoint duals give the multifusion structure.
#check DualModuleCategory.multifusion

-- Proposition 9.3.4 · p. 280. For every fusion category over an algebraically closed
-- field of characteristic zero, dim Z(C) = dim(C)². In the book's first step
-- use sphericality for ∑ d(X)². A pivotal structure alone gives ∑ d(X)d(X*).
-- Apply the dimension formula to the sphericalization, identify it with the order-two equivariantization,
-- and cancel the factor 4 using 8.23.13.
#check FusionCenter.pivotal_center_dimension_square
#check FusionCenter.CanonicalCover.equivariantizationEquivalence
#check FusionCenter.sphericalization_center_square
#check FusionCenter.center_square_of_sphericalization
#check FusionCenter.center_dimension_square

-- Corollary 9.3.5 · p. 280. In a ribbon fusion category the ratio dim(C)/dim(X) is an algebraic
-- integer for every simple X. Lifting a simple to the modular center makes the square of this
-- quotient a formal codegree. The original ribbon category may be degenerate.
#check FusionCenter.ribbonDimension_div_simple

-- Corollary 9.3.6 · p. 280. The dimension of each irreducible representation of a finite group
-- over an algebraically closed field of characteristic zero divides the group order. Class sums
-- act by integral scalars. Character orthogonality and integral closedness of ℤ give divisibility
-- over every algebraically closed field of characteristic zero.
#check CatLib.FiniteGroupCharacter.class_scalar_isIntegral
#check CatLib.FiniteGroupCharacter.characterDegreeDividesOrder

-- Theorem 9.3.7 · p. 281. For spherical fusion C the class equation is dim(C) = 1 + ∑_{Z≠1}
-- [F(Z):1] dim(Z), over simple central Z. Each nonzero summand dimension divides dim(C) in the
-- algebraic integers. The multiplicities are dimensions of Hom(𝟙, F(Z)). The vacuum term is one.
-- The modular codegree in the center proves divisibility for each central simple, including those
-- with zero multiplicity.
#check FusionCenter.sphericalClassEquation
#check FusionCenter.sphericalClass_divisibility

-- Example 9.3.8 · p. 281. For Rep(G), each conjugacy class spans a simple subobject of I(1) of
-- dimension equal to the size of that class. Summing gives the class equation.

-- Proposition 9.3.9 · p. 281. Morita dual fusion categories have equal intrinsic
-- dimensions. Their centers have equal dimensions, so 9.3.4 gives equality of
-- squares. Total positivity selects the same square root.
#check AreCategoricallyMoritaEquivalent.center_categoricalDim
#check AreCategoricallyMoritaEquivalent.categoricalDim_of_center_squares
#check AreCategoricallyMoritaEquivalent.categoricalDim
#check DualModuleCategory.globalCategoricalDim

-- Lemma 9.3.10 · p. 281. The rationalized forgetful map from the Grothendieck ring
-- of the center surjects onto the rationalized integral center of the Grothendieck ring.
-- Induction realizes the based-ring averaging operator.
#check BasedRingData.rational_center_surjective
#check GrothendieckRing.centralForget_induction
#check GrothendieckRing.rationalCentralForget_surjective

-- Theorem 9.3.11 · p. 281. The traces of all virtual classes in an irreducible
-- representation of Gr(C) lie in one cyclotomic integer ring. Use 9.1.8 to
-- realize the same fusion rules over ℂ. The proof there goes through the
-- sphericalization and the modular center. Specializing the representation
-- matrices preserves their algebraic traces, even over a different field.
#check FusionCenter.trace_mem_spherical_center_field
#check IntrinsicSphericalization.representation_traces_cyclotomic
#check FusionCategory.exists_complex_categoryTable
#check FusionCategory.exists_complex_grothendieck
#check exists_matrix_specialization
#check exists_algebraic_trace_model
#check cyclotomic_traces_of_complex
#check FusionCategory.representation_traces_cyclotomic

-- Exercise 9.3.12 · p. 282. For an irreducible L of a finite-rank based ring over an
-- algebraically closed field of characteristic zero, show that ∑ᵢ Tr(bᵢ|L)bᵢ* is a nonzero
-- multiple of the central primitive idempotent for L. It kills every other simple
-- representation.

-- Corollary 9.3.13 · p. 282. Every irreducible representation of Gr(C)
-- is defined over a cyclotomic field. A finite integral basis makes
-- the representation finite dimensional. Use 9.3.11 for its traces
-- and pass to an algebraic closure of ℚ by trace conjugacy. The
-- semilinear conjugators have a scalar factor set. Enlarge the
-- cyclotomic field to kill its finitely many local obstructions.
-- Albert–Brauer–Hasse–Noether then kills the global class. The
-- corrected semilinear action supplies a basis of fixed vectors.
-- The final declaration constructs the representation over one
-- finite cyclotomic field and checks scalar extension entry by entry.
-- The rank-one and eigenspace arguments below also give direct
-- descent criteria without the local-to-global theorem.
#check IntrinsicSphericalization.character_defined_over_cyclotomic
#check FusionCategory.character_defined_over_cyclotomic
#check exists_basis_of_matrix_coefficient
#check matrix_coefficient_mem_of_rank_one
#check FusionCategory.cyclotomic_basis_of_rank_one
#check ActionSpan.dense
#check ActionSpan.centralSimple
#check ActionSpan.compression_of_matrix
#check ActionSpan.rank_one_of_trivial_brauer
#check ActionSpan.rank_one_of_eigenspace
#check cyclotomicUnion.span
#check FusionCategory.traces_in_cyclotomicUnion
#check FusionCategory.cyclotomic_basis_of_trivial_brauer
#check FusionCategory.cyclotomic_basis_of_eigenspace
#check FusionCategory.cyclotomic_basis_of_finite_order
#check ActionSpan.equiv_of_trace
#check ActionSpan.algebraic_matrix
#check FusionCategory.cyclotomic_basis_of_algebraic_matrix
#check CyclotomicSplitting.algebraic_matrix_model
#check FusionCategory.cyclotomic_basis
#check FusionCategory.cyclotomic_realization

-- Corollary 9.3.14 · p. 282. One cyclotomic integer ring contains the FP dimensions
-- of all objects. Apply 9.3.11 to the complex-valued FP character. The
-- category itself may be over any algebraically closed characteristic-zero field.
#check IntrinsicSphericalization.fusionFPDim_cyclotomic
#check FusionCategory.fusionFPDim_cyclotomic

/-! ### §9.4. Pseudo-unitary fusion categories -/

-- Proposition 9.4.1 · p. 282. For complex fusion C, |X|² ≤ FPdim(X)² for simple X, and summing
-- gives dim(C) ≤ FPdim(C). The simple bound allows any double-dual comparison. The identity
-- automorphism gives the total bound in the second theorem.
#check squaredNormOfIso
#check fusionFPDim
#check squaredNorm_le_fpDim_sq
#check IntrinsicSphericalization.conjugate_intrinsicDimension_bounds

-- Proposition 9.4.2 · p. 282. For a complex fusion category the quotient dim(C)/FPdim(C) is an
-- algebraic integer at most one. The intrinsic dimension divided by global FP dimension is
-- integral, real, positive and at most one.
#check intrinsicDimension_ratio

-- Remark 9.4.3 · p. 283. Equality of the two total dimensions forces termwise equality of squared
-- norms and squared simple FP dimensions.
#check squaredNorm_eq_fpDim_sq

-- Definition 9.4.4 · p. 283. A complex fusion category is pseudo-unitary when its categorical and
-- Frobenius–Perron dimensions coincide.
#check IsPseudoUnitary

-- Example 9.4.5 · p. 283. The category of complex representations of a finite group is
-- pseudo-unitary.
#check FiniteGroupRepresentations.pseudoUnitary

-- Exercise 9.4.6 · p. 283. In Cₖ(q) prove |Vₘ|² = [m+1]²_q (corrected index, so |V₀|² = 1) and
-- determine pseudo-unitarity as a function of q. Compute the two Yang–Lee squared norms,
-- identify the pseudo-unitary choice and show their Deligne product has integral categorical
-- dimension but nonintegral FP dimension.

-- Remark 9.4.7 · p. 283. The unitary structure of a C*-fusion category implies pseudo-unitarity via
-- positive quantum dimensions.

/-! ### §9.5. Canonical spherical structure -/

-- Proposition 9.5.1 · p. 284. A pseudo-unitary category has a unique spherical structure whose
-- simple dimensions equal the positive FP dimensions. The spherical pivot is determined by its
-- values on simple representatives.
#check IsPseudoUnitary.existsUnique_positivePivot
#check PivotalStructure.ext_of_simple_dimensions

/-! ### §9.6. Integral and weakly integral fusion categories -/

-- Definition 9.6.1 · p. 285. Integrality tests the FP dimension of every object. Weak integrality
-- tests the global FP dimension. The implication from integral to weakly integral follows by
-- summing squares.
#check IsIntegralFusion
#check IsWeaklyIntegralFusion
#check IsIntegralFusion.isWeaklyIntegral

-- Exercise 9.6.2 · p. 285. If all object dimensions of a spherical fusion category are
-- integers, show it is integral and each simple dimension equals ± its FP dimension.

-- Exercise 9.6.3 · p. 285. For q primitive of order eight, show that the Ising category C₂(q)
-- is weakly integral but fails integrality. For k > 2 exclude weak integrality except at k = 4.
-- The erratum gives dimensions 1, √3, 2, √3, 1 at level four, totaling 12 after
-- squaring. The check covers the Tambara–Yamagami model for the order-two case.
#check TambaraYamagami.weaklyIntegral_not_integral_iff

-- Remark 9.6.4 · p. 285. Integral fusion categories are exactly those realized as representations
-- of finite-dimensional semisimple quasi-Hopf algebras.
#check SimpleProjectiveCovers.isIntegral_iff_quasiHopf

-- p. 285, corrected example. In a Tambara–Yamagami category on G, the exceptional
-- simple has dimension √|G|. The global dimension is 2|G|. This gives weak integrality
-- without integrality exactly when |G| is not a square. Ising has |G| = 2.
#check TambaraYamagami.line_fpDim
#check TambaraYamagami.globalFPDim
#check TambaraYamagami.integral_iff_isSquare
#check TambaraYamagami.weaklyIntegral_not_integral_iff

-- Proposition 9.6.5 · p. 285. A complex weakly integral fusion category is pseudo-unitary. The
-- proof applies the conjugate dimension bounds to the intrinsic quotient.
#check IntrinsicSphericalization.pseudoUnitary_of_weaklyIntegral

-- Corollary 9.6.6 · p. 286. In particular its spherical structure with positive simple dimensions
-- is unique. Weak integrality supplies pseudo-unitarity and hence the unique spherical pivot with
-- FP dimensions.
#check IsWeaklyIntegralFusion.existsUnique_positivePivot

-- Corollary 9.6.7 · p. 286. The antipode of a finite-dimensional semisimple Hopf
-- algebra over any field of characteristic zero squares to the identity. For the field
-- step, descend the structure constants and a normalized integral to a countable
-- subfield, embed it in ℂ and check the equality on a basis.
#check ScalarDescent.exists_field_of_definition
#check Affine.exists_numberField_point
#check FusionMultiplicity.Rules.Recoupling.exists_numberField_gauge
#check Categorification.exists_numberField_form
#check FusionCategory.exists_numberField_form
#check DavydovYetter.exists_numberField_tensorator
#check ScalarDescent.dense_specialization
#check ScalarDescent.generic_equivalent_specialization
#check ScalarDescent.exists_numberField_basis
#check ScalarDescent.exists_numberField_form
#check IntegralPairing.antipode_sq_eq_one

-- Remark 9.6.8 · p. 286. The trace of the squared antipode is the ordinary dimension.
-- It is nonzero in characteristic zero, giving cosemisimplicity by the trace criterion.
#check IntegralPairing.trace_antipode_sq_eq_finrank
#check IntegralPairing.cosemisimple_of_semisimple_charZero

-- Proposition 9.6.9 · p. 286. In a weakly integral fusion category, each simple
-- dimension is the square root of a positive integer. The square class of that
-- integer gives the degree of the simple in a faithful grading.
#check IsWeaklyIntegralFusion.simple_fpDim_sqrt
#check IsWeaklyIntegralFusion.exists_squareClassGrading

-- Corollary 9.6.10 · p. 286. Odd integral global dimension forces all object
-- FP dimensions to be integers.
#check isIntegralFusion_of_odd_globalFPDim

-- Proposition 9.6.11 · p. 286. Passing to a dual relative to an indecomposable semisimple module
-- category preserves both integrality and weak integrality. An exact module and a tensor
-- equivalence to its dual are the Morita witness. The proof also works for any fusion category
-- equivalent to this dual.
#check AreCategoricallyMoritaEquivalent.integral
#check AreCategoricallyMoritaEquivalent.weaklyIntegral

-- Exercise 9.6.12 · p. 287. Deduce that the adjoint subcategory of a weakly integral category
-- is integral from the grading of 9.6.9. Its simples have neutral square class.
#check IsWeaklyIntegralFusion.adjoint_le_integral
#check integralClasses_iff

-- Exercise 9.6.13 · p. 287. Show that objects of integral FP dimension form a fusion
-- subcategory, even without any integrality assumption on the ambient fusion category.
-- Remove one simple summand at a time and use positivity in the based ring.
#check integral_fpDim_constituent
#check integralClasses
#check integralClasses_iff
#check ClosedSimpleClasses.fusionCategory

/-! ### §9.7. Group-theoretical fusion categories -/

-- Definition 9.7.1 · p. 287. Group-theoretical fusion categories are exactly the categories Morita
-- equivalent to pointed fusion categories. Here Morita equivalence uses the equivalent center
-- criterion (8.12.3); pointed categories themselves give examples.
#check IsGroupTheoreticalFusion
#check groupTheoretical_of_pointed

-- Example 9.7.2 · p. 287. For the subgroup L, the coboundary of ψ is the inverse of ω restricted
-- to L. The orbits Lg under left multiplication label the simple left A(L,ψ)-modules of this
-- right module category.

-- Remark 9.7.3 · p. 287. For ω = 1, conjugating L and pulling ψ back by inverse conjugation gives
-- the equivalence criterion. The general twisted case has additional cocycle terms.

-- Example 9.7.4 · p. 288. Simple objects of the dual are described by L-double cosets and
-- irreducible projective representations of the stabilizer L ∩ gLg⁻¹ with the induced multiplier.

-- Exercise 9.7.5 · p. 288. Given an action of a finite group G on a finite group L, show that
-- the smash product kᴸ # kG is semisimple in characteristic zero and that its representations
-- form the G-equivariantization of Vec_L and are group-theoretical. For an exact factorization
-- K = GL construct the corresponding bismash Hopf algebra from the mutual actions and prove
-- semisimplicity and group-theoreticality.

-- Remark 9.7.6 · p. 288. Equivariantization can carry a group-theoretical category outside the
-- group-theoretical class.

-- Remark 9.7.7 · p. 288. Group-theoretical categories are integral by Morita invariance of
-- integrality.
#check IsGroupTheoreticalFusion.integral

-- Definition 9.7.8 · p. 289. A multifusion category D is a quotient of a fusion category C
-- when there exists a dominant tensor functor C → D, in the sense of corrected 1.8.3.
#check IsMultifusionQuotient
#check IsMultifusionQuotient.refl

-- Proposition 9.7.9 · p. 289. Fusion subcategories and diagonal blocks of
-- quotients of a group-theoretical category are group-theoretical. Use the
-- pointed Morita partner, restrict its module action and identify the relevant
-- block of the dual. In a multifusion quotient take any simple summand of the unit.
#check ClosedSimpleClasses.pointed_of_pointed
#check IsDominant.exists_simple_retract_of_semisimple
#check BlockMorita.simple_tensor_of_ambient_retract
#check BlockMorita.pointed_of_dominant_pointed
#check HaveEquivalentCenters.exists_restricted_diagonal
#check IsGroupTheoreticalFusion.of_full
#check IsGroupTheoreticalFusion.subcategory
#check HaveEquivalentCenters.exists_quotient_diagonal
#check IsGroupTheoreticalFusion.quotient_diagonal
#check IsMultifusionQuotient.groupTheoretical

/-! ### §9.8. Weakly group-theoretical fusion categories -/

-- Definition 9.8.1 · p. 289. A weakly group-theoretical category has a nilpotent Morita partner. A
-- solvable one has a partner constructed by successive faithful cyclic extensions.
#check IsWeaklyGroupTheoreticalFusion
#check IsSolvableFusion
#check IsCyclicFusionExtension

-- Remark 9.8.2 · p. 289. Weakly group-theoretical categories have integral total FP dimension since
-- their nilpotent partners do. Every nilpotent category is its own witness.
#check ClosedSimpleClasses.exists_nat_fpDim_of_nilpotent
#check IsNilpotentFusion.weaklyIntegral
#check IsWeaklyGroupTheoreticalFusion.weaklyIntegral
#check weaklyGroupTheoretical_of_nilpotent

-- Lemma 9.8.3 · pp. 289–290. If A is a G-extension of A₀ and B₀ is Morita equivalent to
-- A₀, some G-extension of B₀ is Morita equivalent to A. Represent B₀ by bimodules over a
-- connected separable algebra in A₀. The ambient bimodules inherit the grading from A.
-- Their neutral component is linearly tensor equivalent to B₀.
#check AreCategoricallyMoritaEquivalent.exists_connected_presentation
#check FusionGrading.existsUnique_component_of_simple_bimod
#check FusionGrading.tensorBimod_support
#check FusionGrading.exists_faithful_bimodule_grading
#check FusionGrading.exists_connected_bimodule_extension
#check FusionGrading.exists_morita_extension

-- Proposition 9.8.4 · p. 290. Weakly group-theoretical
-- categories are closed under extensions, Morita equivalence, fusion
-- subcategories and diagonal components of quotients. Apply 9.8.3 to
-- extend a nilpotent partner and 9.7.9's diagonal argument to subquotients.
-- Products and centers follow from nilpotent towers for the factors.
-- The bimodules over the regular Galois algebra give a faithfully graded
-- Morita partner of the equivariantization.
#check AreCategoricallyMoritaEquivalent.weaklyGroupTheoretical
#check HaveEquivalentCenters.weaklyGroupTheoretical
#check FusionGrading.weaklyGroupTheoretical
#check TensorConstituents.nilpotent_diagonal
#check IsWeaklyGroupTheoreticalFusion.of_full
#check IsWeaklyGroupTheoreticalFusion.subcategory
#check IsWeaklyGroupTheoreticalFusion.quotient_diagonal
#check IsMultifusionQuotient.weaklyGroupTheoretical
#check IsWeaklyGroupTheoreticalFusion.deligne
#check IsWeaklyGroupTheoreticalFusion.center
#check GaloisAlgebra.exists_graded_partner
#check EquivariantObject.exists_graded_partner
#check IsWeaklyGroupTheoreticalFusion.equivariantization

-- Proposition 9.8.5 · p. 290. Solvability is stable under
-- extensions and equivariantizations by solvable groups, Morita equivalences,
-- products, centers, subcategories and diagonal components of quotients.
-- Both Vec_G^ω and Rep(G) are solvable exactly for solvable G.
-- Commutator descent gives necessity. A character of the last cyclic
-- layer yields a nonunit invertible in every nontrivial solvable category.
#check AreCategoricallyMoritaEquivalent.solvable
#check FusionGrading.cyclicExtension_of_quotient
#check FusionGrading.cyclicallyNilpotent_of_solvable
#check FusionGrading.solvable
#check IsSolvableFusion.deligne
#check IsSolvableFusion.center
#check IsSolvableFusion.subcategory
#check IsSolvableFusion.quotient_diagonal
#check IsMultifusionQuotient.solvable
#check FiniteGroupRepresentations.solvable_iff
#check TwistedGradedVec.solvable_iff
#check IsSolvableFusion.exists_invertible
#check IsSolvableFusion.equivariantization

-- Question 9.8.6 · p. 291. The book asks whether all semisimple Hopf representation categories are
-- weakly group-theoretical, and asks the analogous question for quasi-Hopf algebras. The checked
-- proposition states the Hopf version using reconstruction from a fiber functor.
#check WeaklyGroupTheoreticalFiberQuestion

/-! ### §9.9. Symmetric and Tannakian fusion categories -/

-- Example 9.9.1 · p. 291. In the pointed example symmetry means trivial polarization. More
-- generally a central involution z in G changes the symmetry of Rep(G) by the parity sign to form
-- Rep(G,z).
#check FiniteGroupRepresentations.parityStructure
#check FiniteGroupRepresentations.parityStructure_action

-- Remark 9.9.2 · p. 291. Rep(G,z) consists of super-representations of G on which z acts by the
-- parity operator.
#check FiniteGroupRepresentations.parityBraidedEquivalence

-- Example 9.9.3 · p. 291. For C₂ and its nontrivial element, the resulting symmetric category is
-- sVec.

-- Exercise 9.9.4 · p. 291. Realize each pointed symmetric category in 9.9.1(1) as Rep(G,z). The
-- symmetry relation makes the braid action on V^⊗n descend to Sₙ.
#check InvolutiveCrossing.permutationAction

-- Definition 9.9.5 · p. 292. Symmetric and exterior powers are the maximal quotients of the
-- tensor power on which adjacent swaps act by +1 and −1 respectively. The images
-- below satisfy those universal properties whenever n! is invertible, in particular
-- in the book's characteristic-zero setting.
#check symmetricPower
#check exteriorPower
#check InvolutiveCrossing.adjacent_projection
#check symmetricPower_quotient
#check antisymmetrizer_quotient

-- Remark 9.9.6 · p. 292. They are the homogeneous pieces of the quotients of the tensor algebra by
-- the quadratic relations id−σ and id+σ.

-- Exercise 9.9.7 · p. 292. Construct the Lie bracket of an associative algebra by commutators
-- and the orthogonal and symplectic subalgebras of End(V) by the corresponding form. Work out
-- super skew symmetry, super Jacobi and gl and osp in sVec. Show that Lie modules form a
-- symmetric tensor category. Define internal bialgebras and Hopf algebras and construct the
-- tensor structures on modules and comodules.

-- Exercise 9.9.8 · p. 293. Compute the categorical dimension of the simple x in the pointed
-- symmetric category of 9.9.1(1) as q(x).

-- Exercise 9.9.9 · p. 293. In characteristic zero, for dim V = α prove dim SⁿV = (α+n−1 choose
-- n) and dim ⋀ⁿV = (α choose n). In characteristic p, use the p-cycle to show all object
-- dimensions lie in the prime field. The checks calculate the two characteristic-zero traces.
#check FusionCenter.trace_symmetrizer
#check FusionCenter.trace_antisymmetrizer

-- Exercise 9.9.10 · p. 294. Deduce α ∈ ℤ from algebraic integrality of both binomial sequences
-- in 9.9.9 for all degrees. The exterior sequence alone suffices.
#check intCast_of_integral_choose

-- Corollary 9.9.11 · p. 294. Symmetric fusion categories in characteristic zero are integral.
-- Embed the algebraic FP character values into the ground field. The projector image makes the
-- dimension quotient an integer. The Perron bound forces equality in absolute value for each
-- simple, without an embedding of the ground field into ℂ.
#check FusionCenter.symmetricDimension_int
#check CharacterProjector.quotient_is_dimension
#check integer_spherical_quotient
#check fpDim_eq_abs_of_integer_spherical
#check integral_of_symmetric_over
#check IsIntegralFusion.isWeaklyIntegral

-- Example 9.9.12 · p. 294. A pointed braided fusion category with quadratic form q is positive
-- precisely when q is identically one.

-- Corollary 9.9.13 · p. 294. For a positive symmetric fusion category and dim(X) = d ≥ 0, the
-- (d+1)-st exterior power of X vanishes. The exterior power is the image of the alternating
-- idempotent. Nonnegative integer dimensions on the simples suffice to prove vanishing for every
-- degree above d, over any algebraically closed field of characteristic zero.
#check exteriorPower
#check isZero_of_symmetricDimension_eq_zero
#check antisymmetrizer_eq_zero_of_positive
#check isZero_exteriorPower_of_lt

-- Corollary 9.9.14 · p. 294. The signs of symmetric dimensions determine
-- a unique parity grading. Nonzero even objects have positive dimension
-- and nonzero odd objects have negative dimension. Equality in the triangle
-- inequality for simple tensor products forces multiplicative signs.
#check exists_parity_of_signs
#check exists_positive_symmetry_over
#check Parity.grading
#check Parity.app_of_component
#check Parity.dimension_neutral
#check Parity.dimension_odd
#check FusionGrading.HasDimensionSignsOver
#check existsUnique_signGrading_over

-- Exercise 9.9.15 · p. 294. Multiply the symmetry on a pair of odd homogeneous objects by −1.
-- Prove symmetry, involutivity of this change and the sign change of the dimension on odd
-- objects. Applied to 9.9.14 it produces a positive category.
#check Parity.dimension_koszul

-- Definition 9.9.16 · p. 295. Tannakian means admitting a braided fiber functor to
-- finite-dimensional ordinary vector spaces.
#check IsTannakian

-- Remark 9.9.17 · p. 295. This symmetric fiber functor carries the extra requirement of preserving
-- the given symmetry.

-- Exercise 9.9.18 · p. 295. Show that a Tannakian fusion category has positive dimensions.
#check isTannakian_iff_positive_over

-- Definition 9.9.19 · p. 295. For a symmetric fiber functor F with right adjoint I, the
-- regular algebra A_F = I(𝟙) is commutative. Its modules are sums of the free
-- module A_F, with multiplicity space Hom(𝟙,M). The checks give the algebra
-- and commutativity without a separate lift of F to the center.
#check TensorFunctor.inducedUnitAlgebra
#check TensorFunctor.inducedUnit_commutative_of_braided

-- Exercise 9.9.20 · p. 295. Identify F as a tensor functor with X ↦ Hom(𝟙, X ⊗ A_F).

-- Exercise 9.9.21 · p. 295. Identify the group G_F of tensor automorphisms of F with the
-- algebra automorphisms of A_F. In the comparison functor to Rep(G_F), g acts on F(X) by its
-- component at X.
#check Tannaka.TensorAut

-- Theorem 9.9.22 · p. 295. Over an algebraically closed field of characteristic zero, positivity
-- gives a symmetric fiber functor. Any two such functors are tensor-isomorphic. For the uniqueness
-- proof, the dual of the mixed coalgebra is the commutative algebra of the two regular objects.
-- Its character gives the tensor isomorphism. The comparison with representations of the tensor
-- automorphism group is an equivalence for any such functor.
#check IsPositiveSymmetricOver.isTannakian
#check Tannaka.Representative.mixed_cocommutative
#check Tannaka.exists_monoidalIso_of_braided
#check Tannaka.reconstruct
#check isTannakian_iff_exists_fdRep

-- Remark 9.9.23 · p. 295. Doplicher–Roberts reconstruction gives an analogous characterization of
-- compact-group representations in the symmetric C*-setting.

-- Corollary 9.9.24 · p. 296. A trivial quadratic form gives a braided tensor functor
-- to finite-dimensional vector spaces. We use the alternative from §8.4: the trivial
-- homomorphism to the group of simple vector spaces preserves the quadratic form, so
-- fullness lifts it to a braided functor. The argument works in every characteristic.
#check PointedBraidedFusion.nonempty_arrow_of_trivial_form
#check exists_braided_fiber_of_trivial_fusionForm

-- Corollary 9.9.25 · p. 296. Over an algebraically closed field of characteristic zero, every
-- symmetric fusion category is braided equivalent to Rep(G,z) for a finite group and a central
-- element of square one. The pair is unique up to isomorphism, including when z is the identity.
#check exists_super_rep_equivalence_over
#check Tannaka.IsSuperFiberFunctor.equiv_of_rep
#check Tannaka.super_pair_unique

-- Theorem 9.9.26 · p. 297. A symmetric fusion category over an algebraically closed field of
-- characteristic zero has a super fiber functor. All such functors send the same tensor involution
-- to parity, so the tensor isomorphism from 9.9.22(ii) is even. The comparison functor to
-- Rep(G_F,z_F) is a braided equivalence recovering F on the underlying vector spaces.
#check isSuperTannakian_of_symmetric_over
#check Tannaka.IsSuperFiberFunctor.parity_of_koszul
#check Tannaka.IsSuperFiberFunctor.exists_evenIso
#check Tannaka.IsSuperFiberFunctor.reconstruct_over

-- Exercise 9.9.27 · p. 297. Obtain the super fiber functor theorem 9.9.26 from the ordinary one
-- 9.9.22 by changing the symmetry according to parity.

-- Proposition 9.9.28 · p. 297. Every semisimple triangular Hopf algebra over an algebraically
-- closed field of characteristic zero is isomorphic to a twist of k[G] for a finite group G.
-- Semisimplicity forces finite dimension by the normalized integral. The central parity element
-- z satisfies z² = 1 and may be the identity. The twisted coproduct is J⁻¹ Δ J and the universal
-- R-matrix is (J₂₁)⁻¹ R_z J, where R_z = (1 ⊗ 1 + 1 ⊗ z + z ⊗ 1 − z ⊗ z)/2.
#check finite_of_semisimple
#check ParityR.formula
#check FiniteGroupRepresentations.parityStructure_triangular
#check FiniteGroupRepresentations.parityBraidedEquivalence
#check QuasitriangularStructure.exists_twist_of_braided
#check QuasitriangularStructure.exists_groupAlgebra_twist

-- Remark 9.9.29 · p. 297. The twists appearing in this classification are described by the
-- subgroup-and-cocycle correspondence of 7.12.24.
#check FiniteGroupRepresentations.twistPairClassification

-- Exercise 9.9.30 · p. 297. Prove the equivalence of positivity, the Tannakian property, purely
-- even image for every super fiber functor and symmetric equivalence with Rep(G) for some
-- finite G.

-- Lemma 9.9.31 · p. 297. Dominant braided tensor functors between symmetric
-- fusion categories preserve and reflect the Tannakian property. Pull back an
-- ordinary fiber functor in one direction. In the other, parity is even on the
-- image and hence on all its subquotients by dominance.
#check symmetricDimension_map
#check IsTannakian.of_braided
#check IsTannakian.of_dominant_of_super
#check isTannakian_iff_of_dominant_over

-- Corollary 9.9.32 · p. 297. The neutral part of the sign grading is Tannakian.
-- It is the entire category or has half its FP dimension. Integrality rules
-- out the latter when the total FP dimension is odd.
#check Parity.neutral_isTannakian_over
#check FusionGrading.neutral_eq_top_or_twice_fpDim
#check FusionGrading.neutral_eq_top_of_odd_fpDim
#check isTannakian_of_odd_fpDim_over

-- Exercise 9.9.33 · p. 298. Identify A_F with the inverse image of the left translation algebra
-- Fun(G_F) under the comparison equivalence. Show that multiplication has a unique bimodule
-- splitting. By uniqueness of the fiber functor, the isomorphism class of this algebra depends
-- only on the category.
#check FiniteGroupRepresentations.functionAlgebra

-- Remark 9.9.34 · p. 298. In positive characteristic symmetric fusion categories can fail to be
-- integral and can lack a fiber functor to ordinary vector spaces.

/-! ### §9.10. Existence of a fiber functor -/

-- p. 298, corrected convention. For a commutative ind-algebra A, C_A consists
-- of A-modules in Ind(C), with tensor product over A and unit A. This is a
-- symmetric monoidal category. General modules need not be dualizable and
-- relative tensor product need not be exact. The extension functors below
-- are symmetric monoidal in this sense.

-- Example 9.10.1 · p. 298. In the ind-completion of Vec one can use arbitrary commutative
-- k-algebras. Symmetric algebras are examples of commutative ind-algebras.

-- Exercise 9.10.2 · p. 298. Show that Sᵖ(M ⊕ N) splits into the sum of SⁱM ⊗_A SʲN over i+j =
-- p. Prove the exterior power version as well.

-- Exercise 9.10.3 · p. 299. For ordinary vector spaces, prove that the rigid A-modules are
-- precisely the finitely generated projective modules.

-- Exercise 9.10.4 · p. 299. Check that dualizability is preserved by finite sums, tensor
-- products and retracts. The dimension of a dualizable module is the trace of its identity in
-- End_A(A) ≃ Hom(𝟙,A).

-- Exercise 9.10.5 · p. 299. Prove additivity and multiplicativity of dimension and
-- dualizability of symmetric and exterior powers of dualizable modules.

-- For X in C the free module X ⊗ A is dualizable. Scalar extension carries the
-- dimension to its image and commutes with symmetric and exterior powers.
-- A commutative A-algebra is a commutative algebra B with an algebra map A → B.

-- Example 9.10.6 · p. 299. The symmetric algebra of an A-module is a commutative A-algebra.

-- Exercise 9.10.7 · p. 299. Prove the universal property of S•(M) by extending each A-linear
-- map M → B uniquely to an A-algebra map for commutative B. Scalar extension M ↦ M ⊗_A B is
-- symmetric monoidal, preserves duals and both powers, and sends the trace to its image under
-- Hom(𝟙,A) → Hom(𝟙,B).

-- Lemma 9.10.8 · p. 299. For a dualizable module, all symmetric powers
-- survive iff the regular module splits off after a nonzero commutative
-- extension. Work in the closed abelian category of modules, with a
-- finitely presentable unit and countable products, coproducts and chains.
-- Nonvanishing powers detect a nonnilpotent contraction. Inverting it
-- makes the generator and the rescaled covector into splitting maps.
#check AlternatingPower.symmetrizer_ne_zero_after_split
#check Parity.symmetrizer_zero_of_odd
#check symmetrizer_ne_zero_iff_etale_split
#check exists_contraction_algebra
#check retract_of_contraction
#check symmetrizer_ne_zero_iff_split
#check LocalModules.extensionEquivalence
#check LocalModules.extensionMap
#check LocalModules.symmetrizer_ne_zero_iff_extension

-- Corollary 9.10.9 · p. 300. If dim(X) = d > 0, any i ≤ d copies of
-- the unit split off after scalar extension. The even part of X has
-- dimension at least d. Trivialize it in the neutral subcategory, then
-- transport free modules along the inclusion. The whole category need
-- not be positive, and the extension can be taken connected étale.
#check Parity.even_retract
#check RightModules.freeMapIso
#check IsTannakian.split_retract
#check exists_free_summands_of_dimension

-- Lemma 9.10.10 · p. 300. The complement after splitting off d units
-- vanishes in the positive case. The (d+1)-fold alternator vanishes
-- after any additive braided scalar extension. Inserting and projecting
-- out each distinguished unit in turn leaves the identity on the
-- complement. The free-module result permits the algebra to live in
-- a larger category, without rigidity or finite length there.
#check AlternatingPower.functor_natural
#check AlternatingPower.lower
#check AlternatingPower.isZero_complement
#check IsPositiveSymmetricOver.isZero_after_extension
#check IsPositiveSymmetricOver.isZero_free_complement_in

-- Corollary 9.10.11 · p. 300. One connected étale algebra trivializes
-- all objects of a positive symmetric fusion category, with free ranks
-- equal to their symmetric dimensions. Use 9.9.22(i), proved independently
-- by condensation, and transport the regular function algebra.
#check TrivializesByFreeModules
#check IsTannakian.exists_trivializingAlgebra
#check IsPositiveSymmetricOver.exists_trivializingAlgebra

-- Exercise 9.10.12 · p. 301. With R = Hom(𝟙,A), identify finite sums of A with finite free
-- R-modules by the symmetric monoidal functor Hom(𝟙,−).

-- Corollary 9.10.13 · p. 301. For any positive symmetric fusion category
-- take the coefficient algebra R = k. Its braided fiber functor factors
-- through finite-dimensional vector spaces and preserves the free ranks.
#check IsFiberFunctor.finiteTarget
#check exists_braided_finiteFree_of_positive_over

-- Exercise 9.10.14 · p. 301. For invertible X with trivial self-braiding, show S•(X) = T•(X)
-- and Hom(𝟙,S•(X)) = k[y]. Prove that imposing y = 1 gives a commutative semisimple algebra and
-- use it to reprove 9.9.24.

/-! ### §9.11. Deligne’s theorem for infinite categories -/

-- pp. 301–302. For a supervector space V of dimension m|n with m,n > 0,
-- the natural module for gl(V) illustrates why a sign change need not make
-- all dimensions positive. When m = n even a simple can have dimension zero.

-- Definition 9.11.1 · p. 302. Subexponential growth in the book means the composition lengths of
-- tensor powers of each X admit a bound b_X^n for all n, with b_X > 0.
#check HasSubexponentialGrowth

-- Example 9.11.2 · p. 302. The length of V^{⊗n} in Vec is (dim V)ⁿ, so nonzero V admits the optimal
-- base dim(V). For zero V any positive base works, including in degree zero.
#check FiniteVectorSpaces.length_eq_finrank
#check FiniteVectorSpaces.length_tensorPower
#check FiniteVectorSpaces.subexponentialGrowth

-- Lemma 9.11.3 · p. 302. For a quasi-tensor functor into a finite tensor category,
-- each composition factor has nonzero image of FP dimension at least one. Exactness,
-- additivity on short exact sequences and the tensor comparisons give
-- length(Xⁿ) ≤ FPdim(FX)ⁿ. For X = 0, taking a base of one meets the strict positivity
-- convention in 9.11.1. The source may have infinitely many simple objects.
#check FiniteTensorCategory.one_le_fpDim_of_nonzero
#check QuasiTensorStructure.length_le_fpDim_image
#check QuasiTensorStructure.length_tensorPower_le
#check QuasiTensorStructure.subexponentialGrowth

-- Theorem 9.11.4 · p. 302. For an essentially small symmetric tensor
-- category over an algebraically closed field of characteristic zero,
-- subexponential growth supplies a permutation relation for each object.
-- Applying 9.11.5 gives a super fiber functor over the original field.
-- Any two are isomorphic by an even monoidal natural transformation.
#check HasSubexponentialGrowth.exists_relation
#check HasSubexponentialGrowth.isSuperTannakian_of_essentiallySmall
#check IsSuperTannakian.exists_unique_fiber
#check Tannaka.IsSuperFiberFunctor.exists_evenIso_of_essentiallySmall

-- Theorem 9.11.5 · p. 302. A vanishing invariant Schur functor gives a
-- nonzero permutation relation. This works for the irreducible module
-- of any partition and also for arbitrary nonzero representations.
-- Deligne's splitting argument in Ind, with an odd line adjoined, splits
-- any finite family of objects and short exact sequences. Uniform rank
-- bounds let a reduced product split them simultaneously. A character
-- of the unit endomorphisms then gives a super fiber functor over an
-- algebraically closed extension.
#check TensorPermutation.relation_of_zero_schurPoints
#check TensorPermutation.HasRelation.map
#check TensorPermutation.HasRelation.bound
#check OddLine.split_alternative
#check SplittingTarget.split_of_zero_schurPoints
#check SplittingTarget.split_finite
#check exists_point_algebra
#check SplittingTarget.split_unit_epi
#check SplittingTarget.split_epi
#check SplittingTarget.split_exact
#check SplittingTarget.split_objects_and_sequences
#check Involutions.oddLine
#check SplittingTarget.withParity
#check SplittingTarget.split_families
#check SplittingTarget.split_families_of_growth
#check IndTensor.extend_leftAdjoint
#check IndTensor.monoidal
#check IndTensor.symmetric
#check IndTensor.closed
#check IndTensor.yonedaBraided
#check IndTensor.monoidalLinear
#check IndTensor.yonedaLinear
#check SplittingTarget.ind
#check SplittingTarget.finite_splitting
#check SplittingTarget.finite_splitting_of_growth
#check ReducedProduct.functor
#check ReducedProduct.braidedFunctor
#check ReducedProduct.splitting
#check ReducedProduct.frame
#check UnitCharacter.exists_field
#check OddLine.cross_square
#check SuperFrame.Reduction.tensorFunctor
#check SuperFrame.Reduction.involution_square
#check SuperFrame.Reduction.braided
#check SuperFrame.Reduction.exists_superFiberFunctorOver
#check Tannaka.isSuperFiberFunctorOver_self_iff
#check exists_superFiberFunctorOver_of_relations
#check exists_superFiberFunctorOver_of_zero_schurPoints
#check SplittingTarget.specialize_closed
-- For descent, compare two linearly disjoint copies of the extension.
-- A character of the signed mixed algebra gives an even comparison.
-- Each finite diagram specializes to a rational one. The possible
-- comparison matrices on a single object stabilize by Noetherianity
-- and Chevalley's theorem. Zorn's lemma gives simultaneous bases for
-- all objects, making the arrows, unit, tensorators and parity rational.
#check MatrixCoefficient.Mixed.source_independent
#check MatrixCoefficient.Mixed.scalarPair_injective
#check MatrixCoefficient.Mixed.generic_character
#check Tannaka.IsSuperFiberFunctorOver.exists_evenIso_independent
#check Affine.specialize_independent
#check Affine.MatrixCoset.Parametrization.eq_of_vanishing
#check Affine.MatrixDescent.stable_projection
#check Affine.MatrixDescent.finite_rational
#check Affine.MatrixDescent.exists_ground_frames
#check Tannaka.IsSuperFiberFunctorOver.groundBasis
#check Tannaka.GroundBasis.comparison_monoidal
#check Tannaka.GroundBasis.superFiberFunctor
#check isSuperTannakian_of_relations
#check isSuperTannakian_of_zero_schurPoints
#check TensorPermutation.HasRelation.reflect
#check IsSuperTannakian.pullback
#check isSuperTannakian_of_relations_of_essentiallySmall
#check isSuperTannakian_of_schurFinite
-- Uniqueness uses mixed characters and requires no growth bound.
#check Tannaka.SignedCoefficients.commutative_reduction
#check MatrixCoefficient.Mixed.nontrivial
#check MatrixCoefficient.Mixed.extend_character
#check MatrixCoefficient.Mixed.exists_character
#check MatrixCoefficient.Mixed.exists_evenIso
#check Tannaka.IsSuperFiberFunctor.exists_evenIso_of_essentiallySmall
#check IsSuperTannakian.exists_unique_fiber

-- Proposition 9.11.6 · p. 303. In characteristic zero a symmetric tensor category
-- of subexponential growth is Schur-finite. For every X, all sufficiently large
-- even square partitions give zero. A surviving Young symmetrizer of side 2m would
-- give at least (m!)^m independent endomorphisms by diagonal permutations. This
-- exceeds the square of the length bound. The invariant-tensor description is
-- natural both in X and in the object representing a test point.
#check TensorPermutation.action_natural
#check RectangularTableau.shape_parts
#check RectangularTableau.rep_irreducible
#check RectangularTableau.schur
#check RectangularTableau.invariantsHom
#check RectangularTableau.invariantsHom_pre
#check RectangularTableau.invariantsHom_post
#check RectangularTableau.factorial_le_finrank
#check HasSubexponentialGrowth.eventually_square_schur_isZero
#check HasSubexponentialGrowth.exists_square_schur_isZero
#check HasSubexponentialGrowth.exists_square_invariants_zero

-- Remark 9.11.7 · p. 303. Reconstruction yields the classification of triangular finite-dimensional
-- Hopf algebras in characteristic zero, including nonsemisimple ones.

-- Exercise 9.11.8 · p. 303. For V of superdimension m|n, prove S^λ(V) vanishes exactly if λₘ₊₁
-- ≥ n+1, or equivalently the diagram contains an (m+1) by (n+1) rectangle.

-- p. 303, corrected reconstruction. Write F₁ for F followed by forgetting parity.
-- The ordinary Hopf algebra H is Coend(F₁), and reconstruction gives the category
-- of finite-dimensional H-comodules. The tensor involution induces a character
-- of H. Its adjoint action splits H into even and odd parts.

-- Theorem 9.11.9 · p. 303. Apply 1.10.1 and 5.4.1 to the functor
-- with parity forgotten. The parity automorphism gives a character
-- of the ordinary coend. In the dual form of AEG, Theorem 3.1.1,
-- we work with coordinate functions and right comodules. We keep
-- the coalgebra and change multiplication and antipode by left
-- translation on odd inputs. The two crossing signs of a matrix
-- coefficient give supercommutativity for this new multiplication.
-- Every comodule has exactly one compatible parity, given by the
-- distinguished point. The comparison recovers the original parity.
-- In tensor products the Koszul sign cancels the translation.
#check MatrixCoefficient.tensorCharacter
#check MatrixCoefficient.parityCharacter
#check ParityCharacter.comul_parity
#check ParityCharacter.superMul
#check ParityCharacter.superMul_assoc
#check ParityCharacter.comul_superMul
#check ParityCharacter.superAntipode_left
#check ParityCharacter.superAntipode_right
#check MatrixCoefficient.entry_degree
#check MatrixCoefficient.superEntry_exchange
#check MatrixCoefficient.superEntry_comm
#check MatrixCoefficient.parityCharacter_supercommutative
#check MatrixCoefficient.supergroup
#check MatrixCoefficient.parityPoint
#check AffineSupergroup.ParityPoint.Rep
#check AffineSupergroup.ParityPoint.action_even
#check AffineSupergroup.ParityPoint.map_even
#check AffineSupergroup.ParityPoint.withParity_equivalence
#check MatrixCoefficient.superComparison
#check MatrixCoefficient.comparison_parity
#check MatrixCoefficient.coact_super_tensor
#check MatrixCoefficient.superComparison_isEquivalence
#check Tannaka.IsSuperFiberFunctor.reconstruct_affine
#check Tannaka.IsSuperFiberFunctor.reconstruct_over

-- Remark 9.11.10 · p. 304. For representations of an affine supergroup the reconstruction adds the
-- parity automorphism by a semidirect C₂; the central parity element records how it acts on
-- objects.

-- Definition 9.11.11 · p. 304. The functor of points of Spec(A) on supercommutative
-- algebras is represented by the Hopf superalgebra A. The odd part generates
-- a nil ideal stable under the Hopf operations. The quotient represents the even
-- group. For a tensor generator the coefficient algebra is finitely generated.
#check HopfSuperalgebra
#check AffineSupergroup
#check AffineSupergroup.ParityPoint

-- Exercise 9.11.12 · p. 304. Describe the coordinate algebra of GL(m|n), its points over an
-- exterior algebra and its even group GLₘ × GLₙ. Construct the Berezinian generating the
-- character group, calculate it on local Artinian superalgebras and restrict it to
-- det(a)/det(b) on the even group. Repeat the group construction for the two forms defining
-- OSp. Compute both Lie superalgebras via left-invariant derivations and identify
-- representations with compatible actions of the even group and Lie superalgebra.

-- Exercise 9.11.13 · p. 305. Write a finite supergroup as G₀ acting on a purely odd V, with
-- dual coordinate algebra kG₀ ⋉ ⋀V. Deduce the finite symmetric classification with a central
-- parity element acting by −1 on V, the Chevalley property and nonzero simple dimensions.
-- Classify the case of two simples both invertible, and test the decomposition on GL(m|n).

/-! ### §9.12. The Deligne categories Rep(St ), Rep(GLt ), Rep(Ot ), Rep(Sp2t ) -/

-- §9.12.1 (pp. 305–307). Symmetric groups. Orbits of colorings by n colors are
-- partitions with at most n blocks. In the corrected order P ≤ P′ means that P refines P′. The diagram
-- indexed by P sums the exact orbit indicators of its coarsenings P′.

-- Lemma 9.12.1 · p. 306. The equality-pattern matrices satisfy e_P e_Q = n^N e_(P*Q).
-- Glue P and Q on the middle row. An incompatible boundary has no extensions.
-- For a compatible boundary the extensions are exactly the functions from the blocks
-- missing the boundary to the n colors. Matrix multiplication gives the asserted law.
#check PartitionDiagram.middleEquiv
#check PartitionDiagram.matrix_mul

-- Example 9.12.2 · p. 306. With boundary colors fixed as in the book, two disconnected middle
-- components have independent colors, giving n² compatible assignments.
#check partitionExampleCoefficient

-- Remark 9.12.3 · p. 307. End([m]) in the partition diagram category is the partition algebra
-- P_{m,t}.
#check PartitionDiagram.diagram
#check PartitionDiagram.diagram_comp

-- Definition 9.12.4 · p. 307. Each row is a finite set. Morphisms
-- have a basis of partitions of the two rows. Gluing removes loops
-- for the scalar t, while juxtaposition gives the symmetric tensor
-- product on rows. It extends to finite sums and idempotent summands.
#check PartitionDiagram.Row
#check PartitionDiagram.diagram_comp
#check PartitionDiagram.glue_assoc
#check PartitionDiagram.parallel_comp
#check PartitionDiagram.cross_natural
#check Idempotents.Karoubi
#check PartitionDiagram.DeligneRep
#check PartitionDiagram.rows
#check KaroubiTensor.product
#check KaroubiTensor.restrictIso
#check KaroubiTensor.crossing

-- Theorem 9.12.5 · p. 307. For (i), the group algebra
-- quotient on a minimal row detects the Young projector of a unique
-- partition. This labels the indecomposables for all parameters.
-- At n, specialize rows to finite-dimensional permutation
-- representations on colorings.
-- Matrices constant on simultaneous color orbits lift to diagrams.
-- Multiplication of functions on disjoint sets of positions gives
-- the tensor comparison. The full additive symmetric monoidal functor
-- extends to sums and idempotent summands. A surviving indecomposable
-- has simple image. Each simple occurs from exactly one such class,
-- by minimizing the endomorphism dimension and lifting idempotents.
-- At n, the all-distinct orbit on n+1 vertices has no cokernel.
-- A long cycle acting on distinct colors would have incompatible
-- traces on the hom spaces out of that cokernel and its source.
-- For (ii), the pairing of reversed orbits is diagonal with falling
-- factorial entries. Away from ℕ, nondegeneracy and induction on row
-- length reduce Schur's lemma to Maschke's theorem. This gives an
-- abelian semisimple symmetric tensor category, with every indecomposable
-- simple. For (iii), project simultaneously on colors and positions.
-- The first occurrence of a Specht module is at the number of boxes
-- below its first row. At that degree the place projector for the
-- remaining partition has rank one on the color projector's image.
-- Thus specialization pads the label by a first row, or gives zero
-- if the row would be too short.
-- For the dimension formula in (i), a constant Young projector cuts
-- out the labeled object once, together with summands of smaller size.
-- Permutation diagrams introduce no closed blocks. Thus Hom dimensions
-- between these cuts are independent of t. Triangular subtraction
-- determines the multiplicities and hence the dimension polynomial.
-- For a label of size r only 0, ..., 2r−1 can be exceptional.
#check PartitionDiagram.orbitEquiv
#check PartitionDiagram.evaluate_injective
#check PartitionDiagram.exists_evaluate
#check PartitionDiagram.specialize
#check PartitionDiagram.interpolate
#check PartitionDiagram.interpolate_additive
#check PartitionDiagram.interpolate_full
#check PartitionDiagram.combineIso
#check PartitionDiagram.tensor_natural
#check PartitionDiagram.specializeBraided
#check AdditiveEnvelope.completeBraided
#check PartitionDiagram.interpolateBraided
#check lift_idempotent
#check PartitionDiagram.interpolate_simple_or_zero
#check PartitionDiagram.interpolate_injective
#check PartitionDiagram.exists_survivor
#check PartitionDiagram.interpolate_essSurj
#check PartitionDiagram.discrete_pairing
#check PartitionDiagram.trace_long_cycle
#check PartitionDiagram.trace_cokernel_cycle
#check PartitionDiagram.no_cokernel
#check PartitionDiagram.not_abelian
#check PartitionDiagram.rowPairing
#check PartitionDiagram.close_probe
#check PartitionDiagram.close_nondegenerate
#check PartitionDiagram.factor_diagram
#check PartitionDiagram.regular_new
#check PartitionDiagram.iso_of_nonzero
#check SchurOnIndecomposables.abelian
#check PartitionDiagram.genericAbelian
#check PartitionDiagram.simple_of_indecomposable
#check PartitionDiagram.generic_semisimple
#check PartitionDiagram.generic_tensor
#check PartitionDiagram.abelian_iff
#check Specht.classification
#check Specht.projector_corner
#check Specht.compress
#check PartitionDiagram.symbol_comp
#check PartitionDiagram.symbol_short
#check PartitionDiagram.symbol_ne_zero
#check PartitionDiagram.HasShape
#check PartitionDiagram.labeled
#check PartitionDiagram.labeled_shape
#check PartitionDiagram.labeled_indecomposable
#check PartitionDiagram.iso_of_shape
#check PartitionDiagram.classification
#check PartitionDiagram.classification_apply
#check Specht.depthTailEquiv
#check Specht.joint_rank
#check Specht.joint_pad_rank
#check Specht.colors_occurs
#check Specht.colors_vanish
#check Specht.tail_of_fixed
#check PartitionDiagram.symbol_on_first_row
#check PartitionDiagram.interpolate_places
#check PartitionDiagram.retract_at_depth
#check PartitionDiagram.shape_of_image
#check PartitionDiagram.interpolate_tail
#check PartitionDiagram.interpolate_pad
#check PartitionDiagram.interpolate_zero_iff
#check Specht.firstOccurrenceEquiv
#check PartitionDiagram.interpolate_injective_on
#check PartitionDiagram.Stable.iso
#check PartitionDiagram.dimension_eq_trace
#check PartitionDiagram.dimension_specialize
#check PartitionDiagram.rowTrace_projector
#check PartitionDiagram.pairing_piece
#check PartitionDiagram.pairing_leading
#check PartitionDiagram.AdditiveValue.triangular
#check PartitionDiagram.stable_multiplicity
#check PartitionDiagram.dimensionPolynomial
#check PartitionDiagram.dimension_labeled
#check PartitionDiagram.dimensionPolynomial_nat
#check PartitionDiagram.interpolatesSpecht_iff
#check PartitionDiagram.trace_labeled

-- Remark 9.12.6 · p. 307. A nonzero orbit diagram maps to zero
-- exactly when it prescribes more distinct blocks than available
-- colors. The comparison fails to be faithful at every n, even zero.
#check PartitionDiagram.orbit_ne_zero
#check PartitionDiagram.specialize_orbit_zero_iff
#check PartitionDiagram.interpolate_not_faithful

-- Remark 9.12.7 · p. 307. The partition λ is viewed at large n by adding a long first row of length
-- n−|λ|.

-- §9.12.2 (pp. 307–309). General linear groups. Mixed tensor words use one color
-- for the defining object and the other for its dual. Oriented matchings compose
-- by gluing, with each closed component evaluated at t.

-- Remark 9.12.8 · p. 308. End([r,s]) is the walled Brauer algebra; duality interchanges the two
-- colors in oriented diagrams.

-- Definition 9.12.9 · p. 308. The interpolated GL category is the Karoubi envelope of the additive
-- completion of its oriented-diagram category.
#check OrientedBrauer.DeligneGL

-- Theorem 9.12.10 · p. 308. For (ii), present the rigid
-- symmetric category by a dual pair with circle value t, then complete
-- under sums and retracts. Evaluation on the positive strand identifies
-- classes of k-linear symmetric monoidal functors with isomorphism
-- classes of objects of dimension t. Adding the tensor unit gives
-- restriction (iv). At p−q, (iii) specializes to the tautological
-- GL(p|q) representation using free modules over finite-dimensional
-- supercommutative test algebras. The functor is nonfaithful.
-- For (i), straightening spans by oriented matchings. Singleton rows
-- distinguish them for every t. Contraction and the integral spectrum
-- of Jucys–Murphy operators give nondegenerate trace off ℤ. On new
-- summands in minimal words, only the finite shuffle group contributes
-- to endomorphisms. Maschke gives regularity, hence Schur's lemma.
-- At integers, existence of kernels would force every symmetric
-- tensor evaluation to be faithful by polynomial bounds on ranks
-- along long rows. This contradicts the super specialization.
#check OrientedBrauer.DeligneGL
#check OrientedBrauer.dimension_generator
#check OrientedBrauer.iso_of_generator
#check OrientedBrauer.universalProperty
#check OrientedBrauer.universalProperty_apply
#check OrientedBrauer.restrictGL
#check OrientedBrauer.restrictGLGenerator
#check OrientedBrauer.evaluateSuperGL
#check OrientedBrauer.evaluateSuperGL_not_faithful
#check OrientedBrauer.specializeGL
#check OrientedBrauer.specializeGLGenerator
#check OrientedBrauer.specializeGL_not_faithful
#check OrientedBrauer.Gate.straightens
#check OrientedBrauer.encodes_all
#check OrientedBrauer.cups_top
#check OrientedBrauer.Matching.pattern_injective
#check OrientedBrauer.Matching.eval_value
#check OrientedBrauer.Matching.value_linearIndependent
#check OrientedBrauer.normalForm_span
#check OrientedBrauer.glBasis
#check JucysMurphy.eigenvalue_int
#check OrientedBrauer.casimir_scalar
#check OrientedBrauer.cross_eigenvalue
#check OrientedBrauer.invariant_pairing
#check OrientedBrauer.trace_detects
#check OrientedBrauer.shuffle_group
#check OrientedBrauer.regular_new
#check OrientedBrauer.schur_of_trace
#check OrientedBrauer.gl_generic
#check OrientedBrauer.Weight.polynomial_total
#check OrientedBrauer.polynomial_dimension
#check OrientedBrauer.normalized_rank
#check OrientedBrauer.functional_eq_zero
#check OrientedBrauer.faithful_of_kernels
#check OrientedBrauer.not_abelian_gl_int

-- Exercise 9.12.11 · p. 309. Derive the integer-valued interpolation (9.18) for the dimension
-- of X_{λ,μ} from the Weyl formula. For λ with r parts the factor d_λ is the dimension for GLᵣ
-- of highest weight λ, as corrected in the erratum. Use the analogous rank for μ.

-- §9.12.3 (pp. 309–311). Orthogonal and symplectic groups. For the orthogonal
-- group, invariant tensors vanish in odd degree. Matchings span in degree 2m
-- and are linearly independent for rank at least m.
#check OrientedBrauer.orthogonalBasis

-- Definition 9.12.12 · p. 310. Complete the unoriented matching category under sums and
-- retracts to get Rep(Oₜ). A loop contributes t, a row of r strands is self-dual
-- of dimension tʳ. Changing the form sign gives the symplectic version. Changing
-- the braiding by the parity of the row exchanges the orthogonal parameter t
-- with the symplectic parameter −t.
#check OrientedBrauer.SignedDeligne
#check OrientedBrauer.DeligneO
#check OrientedBrauer.DeligneSp

-- Theorem 9.12.13 · p. 310. In (ii), impose a self-duality
-- with symmetry sign +1 or −1. Evaluation classifies linear symmetric
-- monoidal functors up to isomorphism by the isometry class of the form.
-- For (iv) add a unit line or a hyperbolic alternating plane.
-- The functor in (iii) evaluates nonfaithfully on kᵖ|²ᑫ with its even
-- symmetric form and OSp(p|2q) action, natural over finite-dimensional
-- supercommutative test algebras. For (i), the same proof by
-- contraction and shuffles works with both symmetry signs. An odd
-- singleton at parameter −t distinguishes the skew matchings.
-- At integers, the skew form on a parity reversal also gives a
-- nonfaithful evaluation, so the kernel obstruction applies to Sp.
#check OrientedBrauer.DeligneO
#check OrientedBrauer.DeligneSp
#check OrientedBrauer.SignedForm
#check OrientedBrauer.orthogonalUniversal
#check OrientedBrauer.symplecticUniversal
#check OrientedBrauer.signedUniversal_apply
#check OrientedBrauer.restrictO
#check OrientedBrauer.restrictSp
#check OrientedBrauer.superForm
#check OrientedBrauer.evaluateSuperO
#check OrientedBrauer.evaluateSuperO_not_faithful
#check OrientedBrauer.specializeO
#check OrientedBrauer.specializeOGenerator
#check OrientedBrauer.specializeO_not_faithful
#check OrientedBrauer.Matching.skew_linearIndependent
#check OrientedBrauer.normalForm_linearIndependent
#check OrientedBrauer.matchingBasis
#check OrientedBrauer.finrank_hom
#check OrientedBrauer.orthogonalBasis
#check OrientedBrauer.symplecticBasis
#check OrientedBrauer.orthogonal_generic
#check OrientedBrauer.symplectic_generic
#check OrientedBrauer.evaluateSuperSp_not_faithful
#check OrientedBrauer.not_abelian_orthogonal_int
#check OrientedBrauer.not_abelian_symplectic_int
#check OrientedBrauer.abelian_iff
#check OrientedBrauer.trace_nondegenerate_iff

-- p. 310, corrected stable highest weight. At nonintegral t a partition λ
-- labels the new summand of S^λV, occurring once and absent in smaller degrees.
-- At sufficiently large orthogonal rank the weight is ∑ᵢ(λᵢ−λᵢ₊₁)ωᵢ, with λᵣ₊₁ = 0.

-- Exercise 9.12.14 · p. 311. Interpolate the orthogonal Weyl dimension formula for X_λ and
-- verify that the resulting polynomial takes integer values at integral arguments.

-- Remark 9.12.15 · p. 311. The dimensions of spaces of invariant tensors give superexponential
-- growth in these generic Deligne categories, excluding a supergroup realization.

-- Exercise 9.12.16 · p. 311. Over an algebraically closed field of characteristic p, construct
-- the Karoubian Rep(Sₜ) for each t. Exclude any symmetric monoidal functor to a symmetric
-- tensor category when t lies outside the prime field, even without assuming faithfulness.

/-! ### §9.13. Recognizing group-theoretical fusion categories -/

-- Proposition 9.13.1 · p. 311. If Rep(G) in Z(C) forgets to sums of units,
-- C is a faithful G-extension. The unit columns form a symmetric fiber
-- functor. Crossing a simple object induces a tensor automorphism of this
-- functor, and hence a degree. The half-braiding hexagon gives multiplication.
-- Fullness forces the indicator of the support in the regular representation
-- to be G-invariant, so every degree occurs.
#check CentralFiber.exists_frame
#check CentralFiber.operator_monoidal
#check CentralFiber.degree_apply
#check CentralFiber.degree_mul
#check CentralFiber.fixed_vector
#check CentralFiber.faithful
#check CentralFiber.exists_grading
#check TensorIdentityAut.exists_cyclic_grading
#check TensorIdentityAut.exists_prime_grading_of_unit_lift
#check exists_prime_grading_of_central_embedding
#check FiniteGroupRepresentations.pointed_of_commutative
#check FiniteGroupRepresentations.exists_grading_of_prime_central_rep

-- Proposition 9.13.2 · p. 312. In a nondegenerate braided fusion category,
-- de-equivariantization by Rep(G) has a faithful G-grading. Use 8.24.3
-- to recover the original category by gauging the twisted-local grading.
-- Nondegeneracy is invariant under this equivalence and forces every
-- degree to occur. In (9.20) the simples of degree g are those X in the
-- de-equivariantized category C_G with i_X = g.
#check Deequivariantization.free_isSumOfTensorUnits
#check Deequivariantization.exists_crossed_recovery
#check IsMugerNondegenerate.of_equivalence
#check CrossedBraiding.gauging_nondegenerate_iff
#check Deequivariantization.exists_faithful_grading

-- Exercise 9.13.3 · p. 313. In the de-equivariantization of 9.13.2, show that T_g sends a
-- simple of degree h to one of degree ghg⁻¹.

-- Definition 9.13.4 · p. 313. A Lagrangian subcategory is Tannakian and equals its centralizer. The
-- predicate tests the essential image of a fully faithful braided tensor embedding.
#check IsLagrangianEmbedding

-- Proposition 9.13.5 · p. 313. A nondegenerate braided fusion category has a
-- Lagrangian subcategory exactly when it is a pointed center. In one direction
-- the central representation embedding has square-root dimension. Conversely,
-- the regular function algebra of the Lagrangian subcategory has as many
-- independent endomorphisms as its FP dimension. Its module category is thus
-- pointed, and central induction gives the required braided equivalence.
#check IsLagrangianEmbedding.hasLagrangianRepresentation
#check FusionImage.isLagrangianEmbedding_of_dim_sq
#check Deequivariantization.representationAlgebra_rank
#check Deequivariantization.representationAlgebra_lagrangian
#check PointedFusionCategory.hasLagrangianRepresentation_of_center
#check lagrangianRepresentation_iff_pointedCenter

-- Corollary 9.13.6 · p. 313. A fusion category is group-theoretical exactly
-- when its center has a Lagrangian subcategory. In the reverse direction
-- the pointed Morita partner is exhibited as a category of twisted graded spaces.
#check IsGroupTheoreticalFusion.hasLagrangianRepresentation
#check groupTheoretical_iff_lagrangianRepresentation

-- Exercise 9.13.7 · p. 313. Use an Ising category to test 9.13.5 and 9.13.6 with a
-- self-centralizing subcategory lacking the Tannakian hypothesis. Integrality of the ambient
-- category changes the answer in the next result.

-- Proposition 9.13.8 · p. 313. An integral fusion category is group-theoretical
-- iff the center contains a self-centralizing subcategory. For the reverse
-- implication in [DrGNO1, Theorem 4.8], take the Tannakian part of index at
-- most two and extend its algebra to a Lagrangian algebra. Apply 9.13.1 to
-- the resulting Morita partner. Its integral components have FP dimension
-- at most two, so every simple is invertible.
#check IsGroupTheoreticalFusion.hasLagrangianRepresentation
#check FusionImage.globalFPDim_sq_of_selfCentralizing
#check groupTheoretical_of_selfCentralizing_of_odd_over
#check exists_representation_of_index_le_two
#check exists_partner_trivializing_representation
#check FusionGrading.pointed_of_integral_small_components
#check groupTheoretical_of_selfCentralizing
#check groupTheoretical_iff_selfCentralizing

/-! ### §9.14. Fusion categories of prime power dimension -/

-- Proposition 9.14.1 · p. 314. A fusion category of dimension pⁿ, n > 0,
-- admits a faithful grading by C_p. Over the complex numbers the class
-- equation produces a central lift of the unit. Over an algebraically closed
-- field of characteristic zero transfer the grading along the identification
-- of simple classes preserving all fusion multiplicities.
#check FusionCenter.exists_central_dimension_one
#check FusionGrading.exists_prime_grading_of_spherical
#check FusionGrading.exists_prime_grading
#check FusionCategory.exists_complex_simpleClasses
#check FusionGrading.exists_prime_grading_of_charZero

-- Exercise 9.14.2 · p. 314. Show that a semisimple Hopf algebra of dimension pⁿ, n > 0, has a
-- nonidentity central grouplike element.

-- Corollary 9.14.3 · p. 314. A fusion category of prime-power
-- FP dimension is cyclically nilpotent. Apply 9.14.1 to the category and its successive
-- neutral subcategories. Their FP dimensions decrease by a factor p at each step.
#check ClosedSimpleClasses.neutral_cyclicExtension
#check cyclicallyNilpotent_of_primePower
#check nilpotent_of_primePower
#check cyclicallyNilpotent_of_primePower_of_charZero
#check nilpotent_of_primePower_of_charZero

-- Remark 9.14.4 · p. 314. The group-theoretic specialization states that finite p-groups are
-- nilpotent.
#check IsPGroup.isNilpotent

-- Corollary 9.14.5 · p. 314. Prime FP dimension gives a faithful cyclic
-- grading with one invertible simple per degree. The associator determines
-- a 3-cocycle on C_p. The reconstruction gives a linear tensor equivalence.
#check FusionGrading.pointed_of_prime_globalFPDim_of_charZero
#check FusionGrading.exists_twistedEquivalence
#check PointedFusionCategory.primePresentation_of_charZero

-- Corollary 9.14.6 · p. 314. Work over an algebraically closed field of
-- characteristic zero as on p. 275. For a semisimple quasi-Hopf algebra of
-- prime dimension p, 9.14.5 makes the simples one-dimensional. Transport the
-- resulting ordinary coproduct to k[C_p]. Evaluating the associator on triples
-- of characters gives the 3-cocycle and the gauge equivalence has trivial twist.
#check QuasiBialgebra.IsQuasiHopf.commute_of_prime
#check QuasiAntipode.ordinaryHopf
#check PrimeDimension.kacZhu
#check QuasiBialgebra.Character.scalar_pentagon
#check QuasiBialgebra.Character.ext₃
#check QuasiBialgebra.Character.transport
#check QuasiBialgebra.IsQuasiHopf.cyclic_of_prime

-- Corollary 9.14.7 · p. 314. Over an algebraically closed field of
-- characteristic zero a Hopf algebra of prime dimension p is isomorphic to
-- k[C_p]. Over any field of characteristic zero it is semisimple, commutative
-- and cocommutative, and the classification holds after algebraic closure.
#check PrimeDimension.isSemisimpleRing
#check PrimeDimension.commute
#check PrimeDimension.isCocomm
#check PrimeDimension.kacZhu
#check PrimeDimension.kacZhu_baseChange

-- Conjecture 9.14.8 · p. 315. The book conjectures the same classification for arbitrary finite
-- tensor categories of prime FP dimension. By 9.14.5 the remaining assertion is semisimplicity. The
-- proposition records this conjecture.
#check PrimeDimensionSemisimplicityConjecture

-- Proposition 9.14.9 · p. 315. A category of dimension p² is pointed
-- except for the two nonpointed Ising categories at p = 2.
-- Use the explicit sl₂ truncated product of Example 8.18.5. Start
-- with the three Weyl modules below the affine wall at 3. Objects
-- are summands of finite sums of tensor words. Intertwiners preserve
-- the integer weights, the four generators and all divided powers.
-- In each binary product, the complement of the retained channels
-- is negligible for Tr(Kf). Resolution of identities then gives the
-- three Schur generators of the actual trace quotient.
-- The path inclusions and projections exhibit both threefold products
-- as biproducts. The matrix of ordinary reassociation in those bases
-- gives the quantum recoupling, with vacuum entry −(q + q⁻¹)/2.
-- Thus the earlier parameter is −q. The comparison is natural and
-- the projection is strong monoidal on arbitrary summands.
-- This construction uses the tensor-generated model of the tilting
-- category. It needs no classification of indecomposable tiltings.
-- At level two the three-generator and fundamental-generator models give
-- monoidally equivalent trace quotients. The comparison identifies each
-- alcove summand with the Weyl module of the same highest weight.
#check FusionGrading.pointed_of_odd_prime_square
#check FusionGrading.pointed_of_integral_prime_square
#check FusionGrading.isingEquivalence_of_four_nonpointed
#check FusionGrading.prime_square_classification
#check TambaraYamagami.cyclic_two_equivalent_iff
#check FusionGrading.simple_sq_of_prime_square_of_charZero
#check FusionGrading.prime_square_classification_of_charZero
#check TambaraYamagami.ising_equivalent_iff
#check VerlindeTwo.representation
#check VerlindeTwo.tensorRepresentation_gen
#check VerlindeTwo.channel_iff
#check VerlindeTwo.inc
#check VerlindeTwo.proj
#check VerlindeTwo.retract
#check VerlindeTwo.inc_linear
#check VerlindeTwo.proj_linear
#check VerlindeTwo.inc_weight
#check VerlindeTwo.proj_weight
#check VerlindeTwo.pairAction_pow
#check VerlindeTwo.vector_raise_four
#check VerlindeTwo.vector_lower_four
#check VerlindeTwo.inc_dividedPower
#check VerlindeTwo.proj_dividedPower
#check VerlindeTwo.schur
#check VerlindeTwo.quantumDimension_ne_zero
#check VerlindeTwo.orthogonal
#check VerlindeTwo.pathMatrix
#check VerlindeTwo.path_intertwines
#check VerlindeTwo.different_outputs
#check VerlindeTwo.path_highest
#check VerlindeTwo.path_scalar
#check VerlindeTwo.overlap_eq
#check VerlindeTwo.quantumRecoupling_eq
#check VerlindeTwo.recoupling_on_modules
#check VerlindeTwo.Reduced
#check VerlindeTwo.prime_square
#check QuantumSL2.DividedIntertwines
#check VerlindeTwo.inc_divided
#check VerlindeTwo.proj_divided
#check VerlindeTwo.path_divided
#check VerlindeTwo.complement_negligible
#check VerlindeTwo.pair_resolution
#check VerlindeTwo.Envelope.resolve
#check VerlindeTwo.Envelope.negligible_iff
#check QuantumSL2.Generators.Summand.representation_gen
#check QuantumSL2.Generators.Summand.sourceMonoidal
#check VerlindeTwo.Summand.qtrace
#check VerlindeTwo.Summand.channelIsBilimit
#check VerlindeTwo.Summand.generators
#check VerlindeTwo.Summand.comparison
#check VerlindeTwo.Summand.pairCoordinates_inclusion
#check VerlindeTwo.Summand.leftTreeIsBilimit
#check VerlindeTwo.Summand.rightTreeIsBilimit
#check VerlindeTwo.Summand.recoupling_in_quotient
#check VerlindeTwo.Summand.tensorModules_naturality
#check VerlindeTwo.Summand.tensorModules_weights
#check VerlindeTwo.Summand.associator_on_alcove
#check VerlindeTwo.Summand.projection_associativity
#check VerlindeTwo.Summand.projection_left_unit
#check VerlindeTwo.Summand.projection_right_unit
#check VerlindeTwo.Summand.projectionMonoidal
#check VerlindeTwo.Summand.fusion
#check VerlindeTwo.Summand.rank
#check VerlindeTwo.prime_square_quotient
#check VerlindeTwo.tiltingQuotientEquivalence
#check VerlindeTwo.tiltingSimpleIso
#check VerlindeTwo.quotientComparisonIsMonoidal

-- Corollary 9.14.10 · p. 315. Over an algebraically closed field of
-- characteristic zero a semisimple Hopf algebra of dimension p² is the group
-- algebra of C_(p²) or C_p × C_p. The classification also holds after
-- extension of scalars from any characteristic-zero field to its algebraic closure.
#check group_prime_square_cases
#check PrimeSquareDimension.classification
#check PrimeSquareDimension.classification_baseChange

-- Remark 9.14.11 · p. 315. Taft algebras give nonsemisimple examples of dimension p².

-- Proposition 9.14.12 · p. 315. For a maximal symmetric fusion subcategory K
-- of a nilpotent braided fusion category, the adjoint subcategory of its
-- centralizer is contained in K. Descend the central series and use maximality.
#check ClosedSimpleClasses.adjoint_centralizer_le_of_maximal_symmetric

-- Corollary 9.14.13 · p. 316. The centralizer of K has a faithful abelian
-- grading with neutral component K. The neutral component determines the
-- grading group and grading up to equivalence.
#check ClosedSimpleClasses.centralizerGrading_of_maximal_symmetric

-- Theorem 9.14.14 · p. 316. If integral braided C contains symmetric K with
-- (K′)_ad ⊆ K, then C is group-theoretical. In Z(C) the positive and negative
-- monodromy scalars cancel on the diagonal generators. Intersections with
-- the two sections give self-centrality, so 9.13.8 applies.
#check IsTannakian.groupTheoretical
#check pointedMoritaWitness_of_symmetric
#check groupTheoretical_of_symmetric_over
#check FusionCenter.DiagonalGenerator.centralizes
#check FusionCenter.diagonal_selfCentralizing
#check groupTheoretical_of_adjoint_centralizer_le

-- Corollary 9.14.15 · p. 316. Every integral nilpotent braided fusion category
-- is group-theoretical. A maximal symmetric subcategory supplies the adjoint
-- inclusion required by 9.14.14.
#check ClosedSimpleClasses.exists_symmetric_centralizer_adjoint
#check groupTheoretical_of_adjoint_centralizer_le
#check groupTheoretical_of_integral_nilpotent_braided

-- Corollary 9.14.16 · p. 317. An integral fusion category of prime-power
-- dimension is group-theoretical. Its center is integral and nilpotent by
-- 9.14.3. Apply 9.14.15 and descend along the dominant forgetful functor
-- by 9.7.9. This includes semisimple Hopf and quasi-Hopf algebras.
#check FusionCenter.integral_center
#check FusionCenter.nilpotent_center_of_primePower
#check FusionCenter.exists_symmetric_center_of_primePower
#check FusionCenter.groupTheoretical_of_prime_or_prime_square
#check IsGroupTheoreticalFusion.quotient
#check groupTheoretical_of_integral_nilpotent_center
#check groupTheoretical_of_integral_primePower_over
#check groupTheoretical_of_integral_primePower
#check QuasiBialgebra.IsQuasiHopf.groupTheoretical_of_primePower
#check FiniteModuleRep.groupTheoretical_of_primePower

-- Remark 9.14.17 · p. 317. For odd prime-power FP dimension, integrality follows already from
-- 9.6.10.
#check isIntegralFusion_of_odd_globalFPDim

/-! ### §9.15. Burnside’s theorem for fusion categories -/

-- Lemma 9.15.1 · p. 317. For coprime simple dimensions the normalized
-- Hopf link is integral. A nonzero integral average of roots of unity
-- forces the monodromy eigenvalues to agree. A common field of definition
-- and descent of the positive ribbon structure give the dichotomy over
-- every algebraically closed field of characteristic zero.
#check normalized_link_isIntegral_of_coprime
#check eq_of_integral_root_average_over
#check FusionCenter.projectivelyCentralizes_or_link_eq_zero
#check FusionCenter.integral_coprime_link
#check IsWeaklyIntegralFusion.exists_positive_ribbon
#check IsIntegralFusion.exists_positive_ribbon
#check FusionCenter.integral_coprime_link_of_charZero

-- Corollary 9.15.2 · p. 317. An integral nondegenerate braided
-- fusion category with a simple object of dimension pʳ > 1 contains a
-- nontrivial symmetric fusion subcategory. S-orthogonality gives a nonzero
-- link of coprime dimension. Apply the proper subcategory argument to
-- a common braided form and transfer the symmetric subcategory.
#check FusionCenter.exists_nonzero_link_prime_to
#check FusionCenter.exists_proper_of_simple_prime_power
#check exists_symmetric_of_prime_power_simple
#check exists_symmetric_of_prime_power_simple_of_charZero

-- Definition 9.15.3 · p. 318. A braided fusion category is slightly degenerate when its
-- symmetric center is braided equivalent to sVec. Among degenerate categories
-- this excludes precisely those with a nontrivial Tannakian subcategory in the center.
#check SuperCenter
#check IsSlightlyDegenerate

-- Proposition 9.15.4 · p. 318. The transparent odd line fixes no simple under
-- tensor product. In the pointed case a sign character detects that odd line.
-- Its even subcategory is pointed and nondegenerate, and sVec times this
-- subcategory is braided tensor equivalent to the original category.
#check SVec.drinfeldDimension_oddLine
#check SVec.oddLine_tensor_not_iso
#check SuperCenter.exists_sign
#check SuperCenter.even_nondegenerate
#check SuperCenter.exists_pointed_factorization

-- Corollary 9.15.5 · p. 318. A slightly degenerate integral fusion category of
-- dimension greater than two has an odd-dimensional simple outside its symmetric center.
-- For a nontransparent simple X, the unit occurs once in X ⊗ Xᘁ and the odd line
-- has multiplicity zero. If every nontransparent simple had even FP dimension,
-- the two sides of the simple decomposition of X ⊗ Xᘁ would have different parity.
#check SuperCenter.simple_iso_unit_or_odd
#check SuperCenter.exists_nontransparent_simple
#check SuperCenter.oddLine_multiplicity_tensor_dual
#check SuperCenter.exists_odd_simple_outside_center

-- Proposition 9.15.6 · p. 318. A simple object of dimension pʳ with
-- odd prime p and r > 0 forces a nontrivial Tannakian subcategory in a
-- slightly degenerate integral fusion category. The vanishing S-row
-- produces a projectively centralizing partner. The resulting Tannakian
-- subcategory descends via the common braided form.
#check FusionCenter.ribbonRowSum_of_not_transparent
#check SuperCenter.exists_nontransparent_prime_to_partner
#check exists_nontrivial_tannakian_of_symmetric
#check SuperCenter.exists_tannakian_of_prime_power
#check SuperCenter.exists_tannakian_of_prime_power_of_charZero

-- Proposition 9.15.7 · p. 319. An integral nondegenerate braided
-- category of dimension pᵃqᵇ > 1 contains a nonunit invertible simple.
-- The dimension argument gives either such a simple or a nontrivial
-- symmetric subcategory. In the latter case use Burnside's theorem
-- and a nontrivial linear character.
#check invertible_or_symmetric_of_two_prime_dimension
#check FiniteGroupCharacter.solvable_of_card_dvd_two_prime_powers
#check FiniteGroupRepresentations.exists_characterLine_of_two_prime_order
#check exists_invertible_of_two_prime_dimension
#check exists_invertible_of_two_prime_dimension_of_charZero

-- Lemma 9.15.8 · p. 319. In dimension 2ʳqˢ > 2 with exactly two
-- invertible classes, both are transparent. For slightly degenerate
-- integral C, Corollary 9.15.5 and divisibility give a nontransparent
-- simple of dimension qᵉ with e > 0. Apply Proposition 9.15.6.
#check SuperCenter.invertible_is_transparent_of_card_two
#check SuperCenter.exists_odd_prime_power_simple
#check SuperCenter.exists_tannakian_of_two_invertibles
#check SuperCenter.exists_tannakian_of_two_invertibles_of_charZero

-- Theorem 9.15.9 · p. 319. Every fusion category of FP dimension
-- pʳqˢ is solvable. In the nonintegral case use a faithful binary
-- grading and 9.8.5(i), as in the authors' correction. In the integral
-- case the center is nilpotent or contains a nontrivial Tannakian
-- subcategory. The first case is group-theoretical. In the second
-- pass to a graded Morita partner and induct on the smaller dimension
-- of its neutral component. Use 9.8.3 to transport the resulting tower.
#check FusionGrading.exists_morita_extension
#check solvable_of_primePower_of_charZero
#check cyclicallyNilpotent_of_pointed_two_prime_dimension
#check IsGroupTheoreticalFusion.solvable_of_two_prime_dimension
#check TwistedGradedVec.cyclicallyNilpotent_of_two_prime_order
#check FiniteGroupRepresentations.solvable_of_two_prime_order
#check integral_or_binary_grading
#check nilpotent_or_tannakian_of_two_prime_dimension
#check FusionGrading.solvable_of_two_prime
#check exists_graded_partner_of_tannakian
#check solvable_of_two_prime_tannakian
#check solvable_of_two_prime_dimension

/-! ### §9.16. Lifting theory -/

-- Theorem 9.16.1 · p. 320. Use the corrected hypothesis of a complete
-- local Noetherian domain (EGNO errata, §9.16). For any split fusion
-- category of nonzero dimension, H⁴ removes successive pentagon
-- obstructions. The limit and the two vacuum contractions produce a
-- rigid lift. H³ gives an integral change of bases reducing to the
-- identity. Every field fiber has the original fusion table and is
-- unique up to linear tensor equivalence. The proof works over any
-- complete local base and includes descent to arbitrary residue fields.
-- The uncorrected claim fails for a C₃ associator over 𝔽₇ with base ℤ₍₇₎.
#check PointedFusionCategory.good_reduction
#check PointedFusionCategory.exists_henselian_lift
#check PointedForm.exists_unique_lift
#check PointedForm.lift_equivalence
#check PointedForm.equivalent_fibers
#check DavydovYetter.subsingleton_H3_of_dimension_ne_zero
#check DavydovYetter.PentagonFamily.exact_of_dimension_ne_zero
#check FusionMultiplicity.Rules.Recoupling.fourth_exact_of_dimension_ne_zero
#check FusionMultiplicity.Rules.Recoupling.exists_lift_of_dimension_ne_zero
#check FusionMultiplicity.Rules.Recoupling.unique_lift_of_dimension_ne_zero
#check FusionMultiplicity.Rules.Recoupling.equivalent_lifts_of_dimension_ne_zero
#check FusionMultiplicity.Rules.Recoupling.vacuum_contraction
#check FusionMultiplicity.Rules.RigidForm.exists_unique_lift
#check RecouplingPresentation.exists_unique_lift
#check FusionCategory.exists_unique_lift
#check FusionMultiplicity.Rules.RigidForm.exists_unique_lift_of_dimension
#check RecouplingPresentation.exists_unique_lift_of_split
#check FusionCategory.exists_unique_lift_of_split
#check LiftingExample.reduction_surjective
#check LiftingExample.ker_reduction
#check LiftingExample.fraction_field
#check LiftingExample.not_complete
#check LiftingExample.dimension
#check LiftingExample.no_recoupling_lift
#check LiftingExample.counterexample

-- Theorem 9.16.2 · p. 321. For any finite-dimensional semisimple
-- and cosemisimple Hopf algebra the antipode squares to the identity
-- and the dimension is nonzero in the field. In positive characteristic
-- pass to an algebraic closure, lift the matrix algebra and correct
-- its coproduct successively over the Witt ring. The limiting bialgebra
-- admits an antipode. Prove involutivity on the characteristic-zero
-- generic fiber and descend it. Passman–Quinn gives the dimension
-- assertion directly and a separate proof for p > (dim H)².
#check IntegralPairing.antipode_four_of_semisimple_dual
#check IntegralPairing.antipode_sq_eq_one
#check IntegralPairing.trace_antipode_sq_eq_finrank
#check IntegralPairing.finrank_ne_zero_of_semisimple_pair
#check IntegralPairing.antipode_sq_of_large_char
#check HasWittBialgebraLift
#check AntipodeLifting.of_special_fiber
#check IntegralPairing.antipode_sq_and_finrank_of_geometric_lifting
#check HopfLifting.cocycle_boundary
#check HopfLifting.correct_obstruction
#check HopfLifting.lift_coproduct
#check HopfLifting.counit_identities
#check HopfLifting.bialgebraLift
#check hasWittBialgebraLift
#check IntegralPairing.antipode_sq_and_finrank
#check IntegralPairing.semisimple_pair_iff

/-! ### §9.17. Bibliographical notes -/

-- Sources for rigidity, pseudo-unitarity, Deligne classification and lifting theory.
-- The corrected source for 9.16.2 is [EtG1] (bibliographical note on p. 322).

/-! ### §9.18. Other results -/

-- §9.18.1 (p. 322). Isocategorical groups have tensor-equivalent representation
-- categories. A symmetric equivalence recovers the group up to isomorphism.
-- Without symmetry the book compares split and nonsplit extensions of Sp₂ₘ(𝔽₂)
-- by its natural module for m ≥ 3. The general description uses extensions by
-- a common module with an invariant nondegenerate skew pairing. The order agrees,
-- and if 4 does not divide the order, the groups are isomorphic. Only the order
-- assertion is proved here for arbitrary isocategorical groups.
#check Isocategorical
#check Isocategorical.card_eq

-- §9.18.2 (pp. 322–323). The authors ask whether every weakly integral fusion
-- category is weakly group-theoretical and whether every fusion category has the
-- Frobenius property. The quotient in the latter question must be an algebraic integer.
-- The book cites the Frobenius property for weakly group-theoretical categories
-- and for weakly integral categories of dimension < 120. It records weak group
-- theoreticality in dimension pqr and, for nondegenerate braided categories,
-- in integral dimension < 1800 or odd integral dimension < 33075. For distinct odd
-- primes p,q,r and in dimension 60 it records group-theoreticality. These cited
-- bounds are statements only. The checked propositions express the two questions.
#check WeakIntegralityQuestion
#check HasFrobeniusProperty

-- §9.18.3 (p. 323). In addition to the cyclotomic trace test of 9.3.11, the
-- eigenvalues α of multiplication by ∑ᵢ bᵢbᵢ* must be d-numbers, so σ(α)/α
-- is an algebraic unit for each Galois automorphism σ. The book conjectures
-- finiteness of categorifiable based rings at fixed rank. The codegree check
-- covers one-dimensional complex characters, the rank bound ranks up to three.
#check IntrinsicSphericalization.ordinaryCodegree_isDNumber
#check finite_tensor_family_of_rank_le_three

-- A near-group category has one noninvertible simple X. Its ring is determined
-- by the group G of invertibles and the coefficient n of X in X². Setting n = 0
-- gives the Tambara–Yamagami rule. The book cites that n ≥ |G| forces G abelian
-- and |G| ∣ n, and asks about finiteness of n for fixed G. The check gives the
-- square formula from a labeling by G and one exceptional simple.
#check category_nearGroup_square

-- §9.18.4 (pp. 323–324). C*-tensor categories have Banach morphism spaces,
-- submultiplicative composition and an involutive conjugate-linear dagger
-- with ‖f* f‖ = ‖f‖². Examples include Hilb and bimodules from finite-index
-- subfactors. The checks give the analytic and monoidal structure.
#check CStarCategory
#check UnitaryMonoidalCategory
#check UnitaryFusionCategory

-- A compact quantum group has a coassociative unital *-homomorphism Δ on a
-- unital C*-algebra A. Both (A ⊗ 1)Δ(A) and (1 ⊗ A)Δ(A) must span dense
-- subspaces of A ⊗ A. In finite dimension cancellation gives an antipode.
-- Conjugate representations supply duals. Commutative A gives functions on
-- an ordinary compact group. Woronowicz reconstruction uses a unitary Hilb
-- fiber functor, while Doplicher–Roberts reconstructs an ordinary compact
-- group in the symmetric setting. The book also gives the type-I quantum
-- group completions, free unitary and orthogonal groups and quantum permutations.
-- The analytic reconstruction theorems are statements only.

end Chapter09

end books.Etingof_Tensor_Categories
