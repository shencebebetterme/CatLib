/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-06 19:14:56 +08:00
-/
module

public import CatLib.FusionCategory.Grading.ExtensionClassification
public import CatLib.FusionCategory.Grading.CrossedExtensionClassification
public import CatLib.FusionCategory.Morita.PicardComparison
public import CatLib.FusionCategory.Finiteness.CrossedRankFamily
public import CatLib.Classification.Modular.WZW
public import CatLib.HopfAlgebra.Functions.Quasitriangular
public import CatLib.Models.GradedVec.Twist.DoubleTMatrix
public import CatLib.Models.SuperVectorSpaces
public import CatLib.HopfAlgebra.Quantum.Coquasitriangular
public import CatLib.HopfAlgebra.YetterDrinfeld.NicholsAlgebra
public import CatLib.HopfAlgebra.YetterDrinfeld.Monoidal
public import CatLib.GroupTheory.QuadraticBicharacter
public import CatLib.TensorCategory.Pivotal.Semisimplification
public import CatLib.Modular.CentralCharge
public import CatLib.Models.SlTwo.SU2
public import CatLib.Models.SlTwo.QuantumMonoidal
public import CatLib.ModularFunctor.HandleBlocks
public import CatLib.ModularFunctor.TorusSurgery
public import CatLib.TensorCategory.Crossed.Gauging.Biequivalence
public import CatLib.HopfAlgebra.AssociatedGraded.Bosonization
public import CatLib.TensorCategory.Crossed.TannakianEmbedding
public import CatLib.TensorCategory.Crossed.RecoverGauging
public import CatLib.TensorCategory.Center.FactorizableCenter
public import CatLib.Modular.PremodularTwistBound
public import CatLib.FusionCategory.Grading.MonodromyDirect
public import CatLib.HopfAlgebra.FiniteModuleRep.RibbonCounterexample
public import CatLib.HopfAlgebra.FiniteModuleRep.RibbonFiniteCounterexample
public import CatLib.TensorCategory.Center.FiniteMoritaCriterion
public import CatLib.TensorCategory.Crossed.TwistedLocalBraiding

public import CatLib.FusionCategory.Center.IntrinsicDimensionActions
public import CatLib.TensorCategory.Crossed.RecoverCrossing
public import CatLib.TensorCategory.Crossed.TwistedLocalGrading
public import CatLib.TensorCategory.Crossed.TwistedLocalIso

public import CatLib.FusionCategory.Grading.CenterCategoricalDimension
public import CatLib.FusionCategory.Grading.CategoricalDimension

public import CatLib.FusionCategory.Grading.NeutralDescentEquivalence

public import CatLib.FusionCategory.Grading.NeutralDescent

public import CatLib.HopfAlgebra.Radford.PointedBosonization
public import CatLib.HopfAlgebra.YetterDrinfeld.NicholsCoproductIdeal

public import CatLib.HopfAlgebra.Radford.Bosonization

public import CatLib.HopfAlgebra.Radford.SmashCoproduct

public import CatLib.FusionCategory.Grading.NeutralDominance
public import CatLib.FusionCategory.Grading.IntrinsicDimension
public import CatLib.HopfAlgebra.Radford.YetterDrinfeld

public import CatLib.TensorCategory.Crossed.RepresentationEmbedding
public import CatLib.FusionCategory.Grading.PivotalDimension
public import CatLib.FusionCategory.Grading.NeutralRestriction
public import CatLib.HopfAlgebra.Radford.PointedGrading
public import CatLib.HopfAlgebra.Radford.Multiplication

public import CatLib.FusionCategory.Grading.RepresentationCentralizer
public import CatLib.TensorCategory.Equivariantization.CenterCategoricalDimension

public import CatLib.HopfAlgebra.YetterDrinfeld.NicholsIdeal

public import CatLib.Modular.DatumArithmetic
public import CatLib.Modular.DatumOfRibbon
public import CatLib.Modular.GaussSumTorsion
public import CatLib.Modular.NormalizedRibbon
public import CatLib.Modular.ProjectiveActionOver
public import CatLib.TensorCategory.Condensation.FreeCentral
public import CatLib.FusionCategory.Center.DeligneFactorization
public import CatLib.FusionCategory.Center.MoritaCriterion
public import CatLib.FusionCategory.Center.ProjectiveCongruence
public import CatLib.FusionCategory.Finiteness.RankFiniteness
public import CatLib.FusionCategory.Grading.ComponentCenterLift
public import CatLib.FusionCategory.Grading.ComponentFactorSystem
public import CatLib.FusionCategory.Grading.RealizeComparisons
public import CatLib.FusionCategory.MugerIntersection
public import CatLib.FusionCategory.Witt.Cancellation
public import CatLib.FusionCategory.Witt.CentralFunctor
public import CatLib.Modular.CategoricalVerlinde
public import CatLib.Modular.MugerCriterion
public import CatLib.TensorCategory.Crossed.Nondegenerate
public import CatLib.TensorCategory.Crossed.Trivial
public import CatLib.TensorCategory.Deequivariantization.CanonicalEmbedding
public import CatLib.TensorCategory.Deequivariantization.FunctorRecovery
public import CatLib.TensorCategory.Equivariantization.RepFullyFaithful

import CatLib.Modular.Centralizer

public import CatLib.TensorCategory.Ribbon.RibbonStructures
public import CatLib.FusionCategory.Center.DrinfeldIsomorphism
public import CatLib.TensorCategory.Ribbon.Hierarchy
public import CatLib.CategoryTheory.Monoidal.Duality.DualBraiding
public import CatLib.FusionRing.CharacterOrthogonality
public import CatLib.FusionCategory.Center.RibbonCenter

public import CatLib.TensorCategory.Ribbon.Vafa.Torsion

public import CatLib.TensorCategory.Classification
public import CatLib.TensorCategory.Equivariantization
public import CatLib.Models.Ising
public import CatLib.Modular.Categorification
public import CatLib.TensorCategory.Module.ModuleFunctors
public import CatLib.HopfAlgebra.Quantum.UniversalRMatrix
public import CatLib.HopfAlgebra.QuantumDouble.UniversalRUniqueness
public import CatLib.HopfAlgebra.QuantumDouble.UniversalRFactorizable
public import CatLib.HopfAlgebra.ModuleRep.TwistBraided
public import CatLib.FusionCategory.Pointed.BraidedQuadratic
public import CatLib.FusionCategory.Pointed.BraidedReconstruction
public import CatLib.CategoryTheory.Monoidal.SkeletalBraidedFunctor
public import CatLib.Models.GradedVec.Twist.BraidedClassification
public import CatLib.GroupTheory.SymmetricMultiplier
public import CatLib.TensorCategory.Module.DualCenterBraiding
public import CatLib.TensorCategory.Module.BraidedInductionGeneral
public import CatLib.TensorCategory.Module.BraidedInductionExact
public import CatLib.TensorCategory.Center.BraidedDeligneFunctor
public import CatLib.TensorCategory.Center.Factorizable
public import CatLib.TensorCategory.Center.FactorizationCriterion
public import CatLib.HopfAlgebra.Quantum.DrinfeldFourth
public import CatLib.HopfAlgebra.CosemisimpleCharZero
public import CatLib.HopfAlgebra.QuantumDouble.AntipodeOrder
public import CatLib.TensorCategory.Distinguished.BraidedRadfordComparison
public import CatLib.TensorCategory.Distinguished.FactorizableUnimodular
public import CatLib.HopfAlgebra.FiniteModuleRep.RibbonRecovery
public import CatLib.TensorCategory.Center.FiniteInducedModules
public import CatLib.TensorCategory.Center.CanonicalAlgebraEmbedding
public import CatLib.TensorCategory.Center.ExactCenterCriterion
public import CatLib.Modular.VafaCentralChargeBound
public import CatLib.Modular.NormalizedChoices
public import CatLib.Modular.NormalizedFusionChoices
public import CatLib.Modular.FusionTraceInteger
public import CatLib.Modular.NormalizedRibbonComparison
public import CatLib.FusionCategory.NonsphericalNondegeneracy
public import CatLib.FusionCategory.NonsphericalOrthogonality
public import CatLib.FusionCategory.Center.FactorizableCriterion
public import CatLib.Modular.NormalizedVerlinde
public import CatLib.FusionCategory.CentralizerColumns
public import CatLib.FusionCategory.MugerBraidedDecomposition
public import CatLib.FusionCategory.Grading.MonodromyGrading
public import CatLib.FusionCategory.Grading.PointedCentralizer
public import CatLib.FusionCategory.Dimension.Commuting
public import CatLib.FusionCategory.ProjectiveCentralizerClasses
public import CatLib.FusionCategory.Grading.InvertibleMonodromy
public import CatLib.FusionCategory.Grading.LiftedClassification
public import CatLib.FusionCategory.Morita.CenterFullyFaithful
public import CatLib.TwoCategory.Modules.Relative.EndUniqueness
public import CatLib.TensorCategory.Deequivariantization.BraidedFusion
public import CatLib.FusionCategory.Dimension.CategoricalJoin
public import CatLib.FusionCategory.CentralizerRows
public import CatLib.FusionCategory.Pointed.PreMetricIdentification
public import CatLib.HopfAlgebra.FiniteModuleRep.Drinfeld

namespace books.Etingof_Tensor_Categories

open CatLib

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

/-! ## Chapter 8. Braided categories -/

section Chapter08

open CategoryTheory MonoidalCategory

/-! ### §8.1. Definition of a braided category -/

-- Definition 8.1.1 · p. 195. A natural crossing X ⊗ Y ≅ Y ⊗ X satisfies both hexagons.
#check BraidedCategory.braiding
#check BraidedCategory.hexagon_forward
#check BraidedCategory.hexagon_reverse

-- Definition 8.1.2 · p. 195. The monoidal category together with this crossing is braided.
#check BraidedCategory

-- Remark 8.1.3 · p. 195. One monoidal category can carry inequivalent braidings.

-- Definition 8.1.4 · p. 195. On the same tensor product one can reverse the braiding by using the
-- inverse crossing in the opposite order.
#check reverseBraiding

-- Exercise 8.1.5 · p. 196. Verify both hexagons for the reversed crossing.
#check reverseBraiding

-- Exercise 8.1.6 · p. 196. Express the crossings with the unit through the unitors. Deduce that
-- these crossings are mutual inverses.
#check braiding_leftUnitor
#check braiding_rightUnitor
#check braiding_inv_tensorUnit_left
#check braiding_tensorUnit_right

-- Definition 8.1.7 · p. 196. A strong monoidal functor is braided when it intertwines crossings
-- through its tensor constraints.
#check Functor.Braided

-- Remark 8.1.8 · p. 196. Braidedness is a property of a fixed monoidal functor.
#check Functor.Braided.toMonoidal_injective

-- Exercise 8.1.9 · p. 196. Give the tensor-reversed category a braiding and make the identity on
-- objects into a braided equivalence with it.
#check MonoidalOpposite.instBraiding
#check MonoidalOpposite.mopFunctor_μ
#check MonoidalOpposite.unmopFunctor_μ

-- Proposition 8.1.10 · p. 196. The braid relation for three objects follows from naturality and the
-- hexagons. Mathlib includes the associators explicitly.
#check BraidedCategory.yang_baxter

-- Exercise 8.1.11 · p. 197. Insert associators in the braid relation and prove it without the
-- strictness assumption.
#check BraidedCategory.yang_baxter

-- Definition 8.1.12 · p. 197. In a symmetric category crossing twice gives the identity.
#check SymmetricCategory
#check SymmetricCategory.symmetry

/-! ### §8.2. First examples of braided categories and functors -/

-- Example 8.2.1 · p. 197. Swapping the two factors gives symmetric braidings on sets, vector spaces
-- and group representations. Here is the swap on elements for sets.
#check CategoryTheory.braiding_hom_apply

-- Example 8.2.2 · p. 197. For super vector spaces over a field of characteristic different from two
-- the swap on homogeneous inputs of degrees i,j carries the sign (−1)ⁱʲ.
-- CatLib's characteristic-zero model uses the parity involution of a representation of ℤ/2.
#check SVec
#check SVec.oddLine_crossing

-- Example 8.2.3 · p. 197. A tensor structure on the identity of Vec_G defined by a cocycle μ
-- preserves the ordinary braiding exactly when μ(g,h) = μ(h,g). For the identity on
-- the abelian grading group this is the crossing part of the tensorator equation.
#check AbelianThreeCocycle.tensorator_boundary
#check AbelianThreeCocycle.gauge_crossing

-- Example 8.2.4 · p. 197. Braids are tangles whose strands progress monotonically in the vertical
-- coordinate; juxtaposition and crossing define their braided category.

-- Remark 8.2.5 · p. 198. Inserting the crossing of V with itself into successive positions yields
-- the braid group action on V^{⊗n}; for differently labeled strands one gets a pure braid group
-- action.

-- Remark 8.2.6 · p. 198. The braid group is the fundamental group of the unordered configuration
-- space of n distinct points of the plane.

-- Exercise 8.2.7 · p. 198. Associate a braid to a composite of structural isomorphisms between
-- tensor words. Prove that equal braids give equal maps with fixed source and target.

/-! ### §8.3. Quasitriangular Hopf algebras -/

-- Definition 8.3.1 · p. 198. A universal R-matrix is an invertible element of H ⊗ H satisfying (Δ⊗id)R
-- = R₁₃R₂₃, (id⊗Δ)R = R₁₃R₁₂ and Δᵒᵖ(h) = R Δ(h) R⁻¹.
#check QuasitriangularStructure

-- On all H-modules the crossing is the flip after the action of R. In the other direction the book
-- recovers R by undoing the flip on the regular module and evaluating at 1 ⊗ 1. The checks
-- construct the crossing and verify the braided axioms.
#check ModuleRep.braidingIso
#check ModuleRep.braidedCategory

-- Remark 8.3.2 · p. 198. R satisfies R₁₂R₁₃R₂₃ = R₂₃R₁₃R₁₂, and (R₂₁)⁻¹ realizes the reverse
-- braiding. The check proves the three-leg equation.
#check QuasitriangularStructure.yangBaxter

-- Definition 8.3.3 · p. 198. Triangularity imposes R₂₁ = R⁻¹.
#check QuasitriangularStructure.IsTriangular

-- Example 8.3.4 · p. 199. A cocommutative Hopf algebra admits the triangular element 1 ⊗ 1.
#check QuasitriangularStructure.ofCocommutative
#check QuasitriangularStructure.ofCocommutative_isTriangular

-- Example 8.3.5 · p. 199. The function Hopf algebra on a nonabelian finite group cannot be
-- quasitriangular since its one-dimensional graded simples need not tensor-commute.
#check FiniteFunctions.quasitriangular_iff_commutative

-- Example 8.3.6 · p. 199. For k[C₂] in characteristic different from two, the trivial and super
-- R-matrices yield inequivalent symmetric categories.

-- Example 8.3.7 · p. 199. Sweedler's four-dimensional Hopf algebra has a one-parameter family of
-- triangular structures specializing at zero to the super R-matrix.

-- Proposition 8.3.8 · p. 199. For finite-dimensional H, the canonical tensor of
-- H and its dual is the universal R-matrix in either construction of D(H).
-- Its intertwining identity forces the mixed product in the ordered coordinates.
-- In the paragraph following the proposition, contraction against R₂₁R is a
-- linear isomorphism. The double is nontriangular whenever dim(H) > 1.
#check QuantumDouble.quasitriangular
#check QuantumDouble.universalR_eq_sum
#check QuantumDouble.presentedQuasitriangular
#check QuantumDouble.map_presentedR
#check QuantumDouble.multiplication_of_quasitriangular
#check QuantumDouble.drinfeldEquiv_apply
#check QuantumDouble.drinfeldMap_bijective
#check QuantumDouble.not_isTriangular

-- Example 8.3.9 · p. 199. The double of kG has algebra Fun(G) ⋊ kG for conjugation and R = ∑ g ⊗
-- δ_g. The checks compute the double's action in homogeneous coordinates and its crossing
-- on finite right modules, allowing a normalized associator cocycle.
#check TwistedDouble.tensorVector_basis
#check TwistedDouble.braiding_tensorVector

-- Example 8.3.10 · p. 200. For odd-order q, the small quantum group of sl₂ inherits
-- quasitriangularity from the double of the Taft algebra.

-- Exercise 8.3.11 · p. 200. Derive the truncated universal R-matrix of the small quantum group for
-- sl₂ from the Taft double. For the weight idempotents use Kˢ1ⱼ = qˢʲ1ⱼ.

-- Remark 8.3.12 · p. 200. The small quantum groups of simple Lie algebras also admit universal
-- R-matrices under the root-of-unity conventions in the text.

-- Exercise 8.3.13 · p. 200. For generic q, prove local termination of the R-series on
-- finite-dimensional type I modules for quantum sl₂ and verify the braiding.

-- Proposition 8.3.14 · p. 200. For a normalized twist J, the coproduct is
-- J⁻¹ Δ J and the new R-matrix is (J₂₁)⁻¹ R J. The cocycle gives the two
-- twisted hexagons and the unit conjugating the antipode. The equivalence
-- fixes every module and intertwiner. Its tensorator acts by J, so it
-- preserves the braiding. Neither the algebra nor its modules need be finite-dimensional.
#check TwistedBy.hopfAlgebra
#check QuasitriangularStructure.twist
#check QuasitriangularStructure.twist_isTriangular_iff
#check ModuleRep.moduleEquivalence
#check ModuleRep.retagEquivalence
#check ModuleRep.twistMonoidal
#check ModuleRep.twistBraided

-- Exercise 8.3.15 · p. 200. Prove the twist formula and the braided equivalence of 8.3.14.
#check QuasitriangularStructure.twist
#check ModuleRep.twistBraided

-- Example 8.3.16 · p. 200. Twisting the coopposite quasitriangular Hopf algebra by R restores the
-- original pair. CatLib checks the flipped twist for the opposite direction.
#check QuasitriangularStructure.flipped_isTwist

-- Example 8.3.17 · p. 200. A twist J of kG makes its twist triangular with R = (J₂₁)⁻¹ J.
#check QuasitriangularStructure.ofCocommutative_isTriangular
#check QuasitriangularStructure.twist_isTriangular_iff

-- Remark 8.3.18 · p. 201. Reconstruction for braided categories equipped with quasi-fiber functors
-- gives the quasi-Hopf versions of these structures.

-- Definition 8.3.19 · p. 201. The R-form on H ⊗ H is convolution-invertible. It is multiplicative in
-- the first argument and reverses multiplication in the second under convolution. It intertwines
-- ordinary and opposite products. Cotriangularity means transposition gives its convolution
-- inverse.
#check CoquasitriangularStructure
#check CoquasitriangularStructure.antipode_bijective
#check CoquasitriangularForm.mul_left
#check CoquasitriangularForm.mul_right
#check CoquasitriangularForm.interchange
#check CoquasitriangularStructure.IsCotriangular

-- Example 8.3.20 · p. 201. For finite-dimensional H the universal R defines a coquasitriangular
-- form on H*; triangularity dualizes to cotriangularity.

-- For left coactions the corrected crossing sends x ⊗ y to ∑ R(y₋₁,x₋₁) y₀ ⊗ x₀. Symmetric
-- crossings correspond to cotriangular forms. The checks give the underlying linear map and its
-- value for pure coactions.
#check CoquasitriangularStructure.leftCrossing
#check CoquasitriangularStructure.leftCrossing_tmul

-- Example 8.3.21 · p. 201. A commutative Hopf algebra is cotriangular with R-form ε ⊗ ε.
#check CoquasitriangularStructure.ofCommutative
#check CoquasitriangularStructure.ofCommutative_isCotriangular

-- Example 8.3.22 · p. 201. A bicharacter on an abelian group extends linearly to a
-- coquasitriangular form on its group algebra. For a given R-form, cotriangularity is equivalent
-- to R(g,h)R(h,g) = 1 for every pair. The check proves this corrected test on the group basis.
#check CoquasitriangularStructure.groupAlgebra_isCotriangular_iff

-- Exercise 8.3.23 · p. 201. Dualize the type I braiding to an R-form on the quantum function
-- algebra of SL₂ and compare the resulting comodule braiding with 8.3.13.

-- Remark 8.3.24 · p. 201. A Hopf 2-cocycle transforms a coquasitriangular form by convolution in
-- the dual of the twist formula.

-- Exercise 8.3.25 · p. 202. Write the coboundary axioms with associators and identify them with
-- involutive tensor structures from C to Cᵒᵖ. Use b_{Y,X} ∘ b_{X,Y} = id and require both R₂₁R = 1
-- and Δᵒᵖ(h) = R⁻¹Δ(h)R for the Hopf version. Treat symmetric categories, the formal inverse square
-- root of monodromy, and generic quantum sl₂.

-- Remark 8.3.26 · p. 202. Type-I quantum group representations have a coboundary structure whose
-- crystal limit still has the cactus commutor.

-- Exercise 8.3.27 · p. 202. Present the cactus group by interval reversals, map it onto Sₙ, and
-- study the kernel for n ≤ 4. Construct the action on tensor powers and the pure action on mixed
-- tensors. Relate the latter to the prounipotent completion of the pure braid group.

-- Remark 8.3.28 · p. 203. Pure cactus groups have a geometric realization by fundamental groups of
-- real genus-zero moduli spaces of stable curves with n + 1 labeled points, M̅₀,ₙ₊₁(ℝ).

/-! ### §8.4. Pre-metric groups and pointed braided fusion categories -/

-- Definition 8.4.1 · p. 203. A pre-metric form is invariant under inversion and has bicharacter
-- polarization. Metricity asks that the radical of the polarization be trivial.
#check PreMetricForm
#check PreMetricForm.IsMetric

-- Lemma 8.4.2 · p. 204. The scalar by which a homogeneous line crosses itself depends only
-- on its isomorphism class. Its polarization is the double braiding and it is invariant under
-- inversion. These identities give the quadratic form on the group of invertible classes.
#check PointedBraiding.self_spec_of_iso
#check PointedBraiding.self_mul
#check PointedBraiding.monodromy_mul
#check PointedBraiding.self_inv
#check PointedBraiding.fusionForm

-- Exercise 8.4.3 · p. 204. In a pointed skeleton translate the pentagon and both hexagons into the
-- three cocycle identities for (ω,c) and verify the converse.
#check AbelianThreeCocycle.Laws
#check GradedVec.twistedBraiding

-- Exercise 8.4.4 · p. 204. With trivial associator, prove that the crossings are exactly the
-- bicharacters. The check constructs the cocycle from a bicharacter.
#check AbelianThreeCocycle.ofBicharacter

-- Exercise 8.4.5 · p. 204. Identify the quadratic form on the simple lines as q(g) = c(g,g) and
-- deduce its quadratic identities directly from the cocycle equations.
#check AbelianThreeCocycle.self_line
#check AbelianThreeCocycle.diagonal_mul
#check AbelianThreeCocycle.diagonal_inv

-- Exercise 8.4.6 · p. 204. Classify braided tensor functors between pointed skeletons by a group
-- map f and a tensorator satisfying the boundary equations. For fixed f an isomorphism of
-- tensorators k₁ → k₂ requires d²λ = k₁/k₂ (corrected on p. 205).
#check AbelianThreeCocycle.tensorator_boundary
#check AbelianThreeCocycle.braidedFunctor_iff
#check AbelianThreeCocycle.boundary_eq_iff

-- Definition 8.4.7 · p. 205. Quotient the group of associator–braiding pairs satisfying the
-- pentagon and the two hexagons by the image of the boundary. With the associator boundary
-- printed in (8.12) and the hexagons (8.11), the braiding boundary is j(y,x)/j(x,y).
-- The printed reciprocal fails the right hexagon, already over ℂ for G = ℤ/3.
#check AbelianThreeCocycle.Laws
#check AbelianThreeCocycle.boundary
#check AbelianThreeCocycle.Cohomology

-- Exercise 8.4.8 · p. 205. Classify pointed braided fusion categories with identified simple group
-- G by abelian third cohomology. Removing the identification gives the Aut(G)-orbits.
#check AbelianThreeCocycle.gaugeEquivalence
#check AbelianThreeCocycle.regradeEquivalence
#check AbelianThreeCocycle.braided_equivalent_iff_isometry

-- Theorem 8.4.9 · p. 205. Evaluation of the braiding on the diagonal induces an isomorphism
-- from abelian third cohomology to quadratic forms. The proof treats cyclic groups first
-- and uses the decomposition of finite abelian groups. It allows arbitrary coefficient groups A
-- with commutative multiplication, including kˣ in the book's setting.
#check AbelianThreeCocycle.trace_mk
#check AbelianThreeCocycle.trace_surjective
#check AbelianThreeCocycle.trace_injective
#check AbelianThreeCocycle.traceEquiv

-- Exercise 8.4.10 · p. 205. For G finite abelian of odd order, realize any quadratic form as the
-- diagonal of a bicharacter by halving in G.
#check AbelianThreeCocycle.exists_bicharacter_of_halves
#check AbelianThreeCocycle.trace_surjective_of_odd

-- Exercise 8.4.11 · p. 205. Prove that the ordinary associator class vanishes exactly when q is the
-- diagonal of a bicharacter. Deduce the symmetric case and the equivalent order test on elements of
-- 2-power order.

-- Theorem 8.4.12 · p. 206. Pointed braided fusion categories, with braided tensor functors
-- up to monoidal natural isomorphism, form a category equivalent to finite pre-metric groups.
-- On objects the quadratic form is intrinsic self-braiding. Pushforward and a change of
-- tensorator lift any form-preserving homomorphism, including a noninjective one. The proof
-- works over an algebraically closed field in every characteristic.
#check PointedBraidedFusion.classification
#check PointedBraidedFusion.classification_fusionForm
#check PointedBraidedFusion.Arrow.isTensorFunctor
#check AbelianThreeCocycle.exists_functor_of_isometry
#check exists_monoidalIso_of_braided_simpleIso

-- Exercise 8.4.13 · p. 206. Split a symmetric 2-cocycle on a finite abelian group with values in kˣ
-- as a coboundary.
#check AbelianThreeCocycle.exists_gauge_of_symmetric

/-! ### §8.5. The center as a braided category -/

-- Proposition 8.5.1 · p. 207. The center is braided by evaluating a half-braiding on the other
-- central object. The center in Mathlib uses the outward-facing half-braiding.
#check Center.braidedCategoryCenter

-- Exercise 8.5.2 · p. 207. Identify the center of the tensor-reversed category with the center
-- carrying its reversed braiding.
#check CenterOpposite.functor
#check CenterOpposite.braided

-- Proposition 8.5.3 · p. 207. The center of the dual is braided equivalent to the center
-- with reversed braiding. The comparison tracks the monoidal opposite in the endofunctor
-- product. A nonzero module over a finite tensor category is faithful, as required for transport.
#check DualModuleCategory.faithful_of_nonzero
#check DualModuleCategory.braidedCenterOfNonzero

-- Example 8.5.4 · p. 207. A central G-graded space is a G-equivariant vector bundle on G for
-- conjugation. Simple finite-group examples are labeled by conjugacy classes and irreducibles of
-- their centralizers. For each g the operators u_{g,x} assemble as u_g = ⨁ₓ u_{g,x}.
-- Taking the trivial cocycle specializes the twisted-double description to this example.
#check TwistedDouble.exists_braidedCenterEquivalence
#check TwistedDouble.centerClassification

-- Exercise 8.5.5 · p. 208. For an affine proalgebraic group G, identify the center of
-- finite-dimensional O(G)-modules with finite-dimensional Yetter–Drinfeld modules over the finite
-- dual O(G)° using the crossing v ⊗ w ↦ ∑ v₋₁·w ⊗ v₀ (corrected exercise).

-- Example 8.5.6 · p. 208. For finite-dimensional H, Z(Rep H) is Rep(D(H)) with its canonical
-- braiding. The universal tensor acts by the crossing followed by a flip. For comodules the
-- comparison with Yetter–Drinfeld modules uses the coopposite and a bijective antipode.
#check QuantumDouble.center_fiberEquivalent
#check QuantumDouble.universalR_apply
#check YetterDrinfeldModule.tensorEquivalence
#check YetterDrinfeldModule.gamma_toCenter

-- Exercise 8.5.7 · p. 208. For generic q and the Hopf algebra with gx = q²xg and Δx = x ⊗ g + 1 ⊗
-- x, identify the center of finite-dimensional comodules with the full subcategory of type I
-- quantum sl₂ modules tensored with Vec_ℤ on V_N ⊠ δⱼ with j ≡ N mod 2. Compute its braiding.

/-! ### §8.6. Factorizable braided tensor categories -/

-- Proposition 8.6.1 · p. 208. The positive and negative fully faithful lifts to the center
-- induce a braided tensor functor on their Deligne product. On exterior pairs its tensorator
-- agrees with the two half-braidings. Exactness and faithfulness follow for a simple unit.
#check centerOfBraidedFullyFaithful
#check FusionCenter.centerLiftPositive
#check FusionCenter.centerLiftNegative
#check FusionCenter.centerLiftBraided
#check FusionCenter.centerLiftIso_isMonoidal
#check FusionCenter.centerLift_isTensorFunctor

-- Definition 8.6.2 · p. 209. Factorizability means the canonical functor from C ⊠ Cʳᵉᵛ to the
-- center is an equivalence. This property is independent of the choice of Deligne product.
#check FusionCenter.IsFactorizable
#check FusionCenter.isFactorizable_iff

-- Proposition 8.6.3 · p. 209. The center of a finite tensor category is
-- factorizable in any characteristic. We retain the finiteness assumption
-- on p. 207 used in 7.13.8 and 8.5.3. Morita duality identifies the two
-- exterior factors with the positive and negative sections of the center.
#check FusionCenter.braidedDeligneFactorization
#check FusionCenter.isFactorizable_of_sections
#check DeligneTensorProduct.centerComparison_isEquivalence
#check InternalHochschild.RegularEnvelopingAction.regularPairIso
#check InternalHochschild.RegularEnvelopingAction.negativeSection
#check InternalHochschild.RegularEnvelopingAction.positiveSection
#check FusionCenter.isFactorizable_center
#check FusionCenter.exists_factorizable_center

-- Exercise 8.6.4 · p. 209. For finite-dimensional H compare factorizability of Rep(H) with
-- nondegeneracy of R₂₁R. In (ii)–(iii) use minimality instead. Both legs of R generate the unique
-- minimal Hopf subalgebra, which is the image of the double of the first-leg Hopf algebra.

/-! ### §8.7. Module categories over braided tensor categories -/

-- Proposition 8.7.1 · p. 210. Positive and negative induction are strong monoidal.
-- Their module constraints in (8.20) use the crossing and the inverse of the opposite crossing.
-- The negative source has its tensor factors reversed. On an exact nonzero module over a
-- finite tensor category the resulting functors to the dual are also linear, exact and faithful.
#check ModuleFunctor.braidedInduction
#check ModuleFunctor.reverseBraidedInduction
#check ModuleFunctor.translationFunctorIso
#check DualModuleCategory.positiveInduction_constraint
#check DualModuleCategory.negativeInduction_constraint
#check DualModuleCategory.positive_isTensorFunctor
#check DualModuleCategory.negative_isTensorFunctor

-- Remark 8.7.2 · p. 210. A left module category over a braided tensor category has a compatible
-- right action.

-- Exercise 8.7.3 · p. 210. For finite-dimensional H prove that R⁺(f) = (id ⊗ f)R⁻¹ and R⁻(f) = (f ⊗
-- id)R are Hopf maps from H*ᶜᵒᵖ onto the first and second leg subalgebras. Identify the latter as
-- the coopposite dual of the former. Compare restriction with both inductions under the
-- dual-category equivalence using S⁻¹ on coaction coefficients and the braided change of source for
-- H⁻.

/-! ### §8.8. Commutative algebras and central functors -/

-- Definition 8.8.1 · p. 210. Commutativity of a monoid object means multiplication is invariant
-- under its self-braiding.
#check IsCommMonObj

-- Exercise 8.8.2 · p. 210. Compare commutativity for opposite crossings and for H-module algebras.
-- Form the universal quantum symmetric algebra, multiply tensor products of algebras, and compute
-- examples on graded lines, super vector spaces and the quantum plane. The corrected formulas are
-- S_qᴺ X = X_N ⊠ V_N and xⱼxᵢ = qxᵢxⱼ for i < j in the higher-rank polynomial algebra. Check its
-- Hilbert series.

-- Exercise 8.8.3 · p. 212. Turn a right A-module into a bimodule using either crossing with the
-- commutative algebra A. The central algebra construction works for a chosen half-braiding.
#check CentralMonObj.leftAction
#check CentralMonObj.bimodule
#check CentralMonObj.toBimodFullyFaithful

-- Exercise 8.8.4 · p. 212. Show that the two induced tensor products of right A-modules are
-- opposite to one another.

-- Exercise 8.8.5 · p. 212. Realize H⁺ and H⁻ by the free module functor followed respectively by F⁻
-- and F⁺ into Bimod_C(A)ᵒᵖ. The negative induction has source Cᵒᵖ.

-- Definition 8.8.6 · p. 212. A central structure on F is a braided lift through the center together
-- with a monoidal identification of its underlying functor with F.
#check CentralStructure

-- Remark 8.8.7 · p. 212. The forgetful functor from the center is central via the identity lift.
-- Every braided functor gains a central structure by composing with the lift of 8.6.1.

-- Proposition 8.8.8 · p. 212. The right adjoint of a central tensor functor takes the tensor unit
-- to a commutative algebra. Apply the adjoint construction to the composite of the braided central
-- lift with the forgetful functor.
#check TensorFunctor.inducedUnit_commutative

-- Example 8.8.9 · p. 213. For Rep(G) → Vec that algebra is Fun(G); the forgetful functor from the
-- center of twisted graded spaces gives the algebra of functions on G in the center.

-- Proposition 8.8.10 · p. 213. For commutative algebra A, the free-module functor X ↦ X ⊗ A is
-- central. The inverse crossing in the left action gives EGNO’s module tensor product. The lift
-- uses the original source braiding on generators. Base rigidity supplies preservation of
-- coequalizers. Rigidity of the module category is unnecessary.
#check RightModules.negativeFreeMonoidal
#check CentralCondensation.inductionForgetIso_monoidal
#check RightModules.freeCentralStructure
#check RightModules.freeCentralStructure_crossing
#check RightModules.negativeFree_isTensorFunctor

/-! ### §8.9. The Drinfeld morphism -/

-- Lemma 8.9.1 · p. 214. The cup and cap transpose the opposite crossing
-- into the braiding on a dual. Reversing the braiding gives the inverse formula.
#check braiding_dual_mate
#check inverse_braiding_dual_mate

-- Exercise 8.9.2 · p. 214. Dualize the crossing of X and Y and identify it with the crossing of
-- their duals under the tensor-dual identifications.

-- Proposition 8.9.3 · p. 214. The double braiding relates the Drinfeld comparison
-- on a tensor product to the tensor of the two comparisons.
#check FusionCenter.drinfeldIso_tensor

-- Definition 8.9.4 · p. 215. The Drinfeld morphism to the double dual inserts a coevaluation,
-- braids, then evaluates.
#check drinfeldIso_hom

-- Proposition 8.9.5 · p. 215. Both antipode formulas give R⁻¹. The unit u = ∑ S(bᵢ)aᵢ
-- implements the categorical Drinfeld map and conjugates x to S²(x). Its inverse and
-- both orders of the coproduct formula are explicit. Testing the paired tensor identity
-- on the regular module works even in infinite dimension. The unit uS(u) is central,
-- and g = u⁻¹S(u) is grouplike with g⁻¹xg = S⁴(x).
#check QuasitriangularStructure.antipode_first_R
#check QuasitriangularStructure.inverse_last_R
#check FiniteModuleRep.drinfeldIso_apply
#check QuasitriangularStructure.drinfeldUnit_inv_val
#check QuasitriangularStructure.antipode_sq_conjugate
#check QuasitriangularStructure.delta_drinfeld
#check QuasitriangularStructure.centralDrinfeldUnit_commutes
#check QuasitriangularStructure.drinfeldG_groupLike
#check QuasitriangularStructure.antipode_fourth

-- Exercise 8.9.6 · p. 215. Compute u and its eigenvalues in the finite group double, where u is
-- central and g = 1. For type I quantum sl₂ compute u on V_N as K times q raised to −N(N+2)/2 and
-- deduce g = K⁻².

-- Corollary 8.9.7 · p. 215. The two partial counits of the ordered normal form in D(H)
-- give g = a ⊗ α⁻¹. Restricting its inner action to H gives Radford's S⁴ formula.
-- Pairing the winding action with a functional spells out the dual convention explicitly.
#check QuantumDouble.drinfeldG_factors
#check QuantumDouble.characterAlgHom
#check QuantumDouble.winding_pair
#check QuantumDouble.radford_fourth

-- Exercise 8.9.8 · p. 215. For a left integral λ in D(H)* prove ∑ λ(x₁)x₂ = λ(x)g. Recover the
-- distinguished character of H from the factor α.

-- Corollary 8.9.9 · p. 215. The antipode order divides 4 dim H. The two grouplike factors
-- in D(H) commute and each has order dividing dim H by 6.2.7. Hence their product raised
-- to dim H is one, and the fourth-power conjugation formula gives the bound.
#check QuantumDouble.dual_algebra_groupLike_commute
#check QuantumDouble.drinfeldG_pow_finrank
#check QuantumDouble.antipode_order_dvd

-- Remark 8.9.10 · p. 216. The book records as open whether twice the dimension suffices for every
-- finite-dimensional Hopf algebra.
#check AntipodeTwiceDimensionQuestion

-- Corollary 8.9.11 · p. 216. A finite-dimensional semisimple Hopf algebra over any
-- characteristic-zero field is cosemisimple. Over the algebraic closure Example 7.21.4
-- and Theorem 7.21.12 give nonzero Tr(S²). The normalized integral and trace descend
-- the trace criterion of 7.18.10 to the original field.
#check IntegralPairing.trace_antipode_sq_eq_categoricalDim
#check IntegralPairing.isSemisimpleRing_baseChange
#check IntegralPairing.trace_antipode_sq_baseChange
#check IntegralPairing.cosemisimple_of_semisimple_charZero

/-! ### §8.10. Ribbon monoidal categories -/

-- Definition 8.10.1 · p. 216. A twist balances the double braiding; a ribbon twist additionally
-- commutes with duality.
#check BraidingTwist
#check BalancedCategory.twist
#check RibbonStructure
#check RibbonCategory.ribbon

-- Example 8.10.2 · p. 216. For the double of a finite group the twist acts by u⁻¹. In the type-I
-- quantum sl₂ example the twist eigenvalue is q raised to N(N+2)/2. For the group case
-- the check computes the twist on a homogeneous component in the graded-center model.
#check TwistedGradedVec.twist_on_flux

-- Remark 8.10.3 · p. 216. Framed oriented tangles give the geometric interpretation of the twist
-- and its compatibility with duality.

-- Remark 8.10.4 · p. 217. The ribbon identity in pointed categories recovers the polarization law
-- for the quadratic function of a pre-metric group.
#check PointedBraiding.self_mul

-- Lemma 8.10.5 · p. 217. Withdrawn in the official errata. In symmetric Rep(G) in characteristic
-- p, the indicated scalar can vanish on a simple of dimension divisible by p. Proposition 8.10.6
-- uses the duality identities directly.

-- Proposition 8.10.6 · p. 217. The Drinfeld map is a natural isomorphism from the identity to the
-- double dual in any braided category with right duals. Evaluation identifies its components and
-- proves their naturality.
#check drinfeldIso
#check drinfeldIso_hom
#check FusionCenter.drinfeldNatIso

-- Theorem 8.10.7 · p. 218. After crossing the distinguished object past the second dual and
-- evaluating, the Radford isomorphism is the composite of the two Drinfeld maps in (8.36).
#check Radford.isomorphism_drinfeld

-- Corollary 8.10.8 · p. 219. The distinguished invertible object centralizes every object.
-- Compare 8.10.7 for the given braiding and for its reverse.
#check Radford.distinguished_centralizes

-- Remark 8.10.9 · p. 219. The centrality of the tensor functor C ⊠ Cᵒᵖ → C gives a second proof
-- that the distinguished invertible is transparent.

-- Proposition 8.10.10 · p. 219. In a factorizable finite tensor category, a transparent
-- simple is isomorphic to the unit. Apply this to the distinguished simple from 8.10.8.
#check FusionCenter.simple_iso_unit_of_factorizable
#check FusionCenter.isUnimodular_of_isFactorizable

-- Remark 8.10.11 · p. 220. The proof on p. 219 obtains unimodularity from centralization of the
-- distinguished object and full faithfulness of the center factorization.

-- Proposition 8.10.12 · p. 220. The pivot associated to a twist on a braided fusion
-- category is spherical exactly when that twist respects duality.
#check BraidingTwist.toPivotal
#check BraidingTwist.isSpherical_iff_isRibbon
#check RibbonStructure.isTraceSpherical

-- Remark 8.10.13 · p. 220. Ribbon dimensions take values in the base field; the Frobenius–Perron
-- dimensions take values in the reals.

-- Proposition 8.10.14 · p. 220. Closing the twisted crossing in (8.41)
-- computes the dimension of an object for the associated pivotal structure.
#check RibbonStructure.pivotalDimension_eq_closure
#check RibbonCategory.trace_eq

-- Exercise 8.10.15 · p. 221. Show that the trace of the inverse self-crossing of a simple X equals
-- θ_X⁻¹ dim(X).

-- Remark 8.10.16 · p. 221. When ribbon structures exist, they form a torsor under tensor
-- automorphisms of the identity whose square is the identity on every object. In a fusion
-- category it suffices to test simple objects.
#check RibbonStructure.ribbonTorsor
#check RibbonStructure.selfInverse_iff_square
#check RibbonStructure.selfInverse_iff_on_simples

/-! ### §8.11. Ribbon Hopf algebras -/

-- Definition 8.11.1 · p. 221. A ribbon element v is central and invertible with S(v) = v and Δ(v) =
-- (v⊗v)(R₂₁R)⁻¹.
#check QuasitriangularStructure.RibbonElement

-- Proposition 8.11.2 · p. 221. Partial proof. The twist on finite-dimensional
-- H-modules is the action of v⁻¹ (authors’ correction). For finite-dimensional H
-- this gives a bijection on ribbon structures. On classes it gives a bijection
-- for equivalences preserving the forgetful functor up to monoidal isomorphism.
-- Without this condition, functions on (ℤ/2)³ give two distinct classes with
-- equivalent ribbon categories. For infinite-dimensional H, distinct classes
-- can even induce the same twist on every finite-dimensional representation.
#check QuasitriangularStructure.RibbonElement.toRibbonStructure
#check QuasitriangularStructure.RibbonElement.toRibbonStructure_hom_app
#check QuasitriangularStructure.ribbonElementEquiv
#check QuasitriangularStructure.RibbonIsomorphic
#check QuasitriangularStructure.RibbonFiberEquivalent
#check QuasitriangularStructure.ribbonFiberEquivalent_of_isomorphic
#check QuasitriangularStructure.ribbonFiberEquivalent_iff
#check QuasitriangularStructure.ribbonClassEquiv
#check QuasitriangularStructure.ribbonClassEquiv_mk
#check QuasitriangularStructure.RibbonEquivalent
#check RibbonCube.unmarked_counterexample
#check InvisibleInvolution.infinite_dimensional
#check InvisibleInvolution.invisible
#check InvisibleInvolution.distinct_classes_same_twist

-- Example 8.11.3 · p. 221. Part (i): for every triangular Hopf algebra, v = 1 satisfies all the
-- ribbon-element axioms. Part (ii), identifying the Drinfeld element of the double of a finite group as
-- a ribbon element, is statement only.
#check QuasitriangularStructure.ribbonOne

-- Exercise 8.11.4 · p. 221. Construct a ribbon element for the small quantum group of sl₂ at a root
-- of unity of odd order.

/-! ### §8.12. Characterization of Morita equivalence -/

-- Lemma 8.12.1 · p. 221. For the right adjoint I_C of the center forgetful functor, I_C(X)
-- represents the Z(C)-internal Hom [1,X]. Apply the general representing construction to central
-- forgetting. Its representing object is the right adjoint applied to X.
#check TensorFunctor.unitInternalHom
#check TensorFunctor.unitInternalHom_eval

-- Lemma 8.12.2 · p. 222. The right adjoint I to central forgetting makes I(1) a commutative
-- algebra in Z(C). The assignment X ↦ I(X) is a linear strong monoidal equivalence with
-- its right modules, using the relative tensor product for the inverse braiding. Exactness
-- and central epimorphisms extend the tensor comparison from free objects to every object.
#check CentralEnd.finiteAdjunction
#check FusionCenter.inducedUnit_commutative_reverse
#check CentralEnd.inducedModulesEquivalence
#check CentralEnd.inducedModulesEquivalenceMonoidal

-- Theorem 8.12.3 · p. 222. Finite tensor categories are categorically Morita
-- equivalent exactly when their centers are braided tensor equivalent. For the
-- converse follow Ostrik–Utiralova 5.13–14. A simple quotient of the forgotten
-- algebra gives an exact module category by the stable radical argument. Lift the
-- quotient to the full center, compare with the canonical algebra of the reversed
-- dual, then use FP dimensions to prove that the resulting embedding is invertible.
#check AreCategoricallyMoritaEquivalent.equivalentCentersOfFiniteTensor
#check Bimodule.AlgebraQuotient.monObj
#check Bimodule.exists_simple_quotient
#check CentralEnd.exists_simple_transported_quotient
#check exists_stable_cover
#check exact_of_stable_radical_zero
#check Bimodule.stableRadical_zero_of_simple
#check Bimodule.exact_of_simple
#check Bimodule.finiteTensorOfSimple
#check CentralEnd.fullCenterMap_mono
#check FullCenter.canonicalComparison_isMonHom
#check CenterOpposite.comparison_isMonHom
#check CentralEnd.moduleCenterEquivalence
#check CentralEnd.isIso_of_mono_transportedAlgebra
#check CentralEnd.morita_of_canonical_embedding
#check morita_of_centers_of_exact_centralTranslations
#check categoricallyMoritaEquivalent_iff_equivalentCenters
#check CentralEnd.morita_of_simple_quotient
#check LinearBraidedEquivalence.moritaOfFiniteCenters
#check finiteMoritaEquivalent_iff_equivalentCenters

/-! ### §8.13. The S-matrix of a pre-modular category -/

-- Definition 8.13.1 · p. 224. A pre-modular category is a fusion category carrying a braiding and
-- ribbon structure. Its spherical pivot is induced by the twist and the Drinfeld isomorphism.
#check PremodularCategory
#check PremodularCategory.toSphericalFusionCategory

-- Definition 8.13.2 · p. 224. Its S-matrix takes the scalar trace of the double braiding on each
-- pair of simple representatives.
#check RibbonStructure.sMatrix

-- Remark 8.13.3 · p. 224. S is symmetric, unchanged by dualizing both simple labels, and its unit
-- row is the vector of dimensions. The dual transfer check here assumes modularity.
#check RibbonStructure.sMatrix_comm
#check FusionCenter.sMatrix_vacuum_over
#check FusionCenter.sMatrix_move_dual_over

-- Definition 8.13.4 · p. 224. Modularity asks for a nonzero determinant of the unnormalized
-- S-matrix over the base field. The category carries the ribbon structure used for these traces.
#check RibbonStructure.IsModular
#check ModularFusionCategory.modular
#check ModularFusionCategory.isUnit_sMatrix

-- Example 8.13.5 · p. 224. For a pointed category the S-entry is the polarized bicharacter. The
-- symmetry of this formula is checked below; nondegeneracy of the form is equivalent to modularity.
#check PreMetricForm.pointedS
#check PreMetricForm.pointedS_comm

-- Example 8.13.6 · p. 224. For Z(Vec_G) the entries are character sums over commuting elements in
-- the conjugacy classes labeling the two simples. In a label (C,V) the chosen element a lies in C.
#check TwistedGradedVec.sMatrix_eq_sum
#check TwistedDouble.fluxCharacter_label

-- Exercise 8.13.7 · p. 225. Derive the character formula for the Hopf links of Z(Vec_G) and the
-- twist scalar χ_V(a)/dim V for the label (C,V) of (8.47).
#check TwistedDouble.normalizedS_label
#check TwistedDouble.twistScalar_label

-- Proposition 8.13.8 · p. 225. The balancing formula reads θ_X θ_Y s_XY = ∑_Z N_XY^Z θ_Z dim(Z).
-- The balancing trace gives the identity over every algebraically closed field.
#check FusionCenter.sMatrix_balancing_sum_over

-- Remark 8.13.9 · p. 225. The relation between twists and S can be used to recover S from the
-- fusion rules and the twist eigenvalues.
#check FusionCenter.sMatrix_balancing_sum_over

-- Proposition 8.13.10 · p. 225. For simple X,Y,Z, s_XY s_XZ = dim(X) ∑_W N_YZ^W s_XW. The product
-- formula uses the categorical tensor multiplicities, without assuming modularity or
-- characteristic zero.
#check FusionCenter.sMatrix_product_over

-- Proposition 8.13.11 · p. 226. Each normalized row Y ↦ s_XY/dim(X) is a character of the
-- Grothendieck ring with algebraic-integer values. Normalization yields a character of the actual
-- Grothendieck ring. Its integral basis proves integrality over ℤ.
#check FusionCenter.hopfLinkCharacterOver
#check FusionCenter.hopfLinkCharacter_simple_over
#check FusionCenter.hopfLinkRatio_isIntegral_over

-- Remark 8.13.12 · p. 226. The partial double-braiding trace extends the character construction to
-- ribbon categories even when the pivotal dimension can vanish.

-- Exercise 8.13.13 · p. 226. Trace the second leg of R₂₁R with the pivot to construct the
-- Drinfeld–Reshetikhin ring map to the center. Identify the action on simples and compute the
-- quantum sl₂ Casimir, its classical limit, eigenvalues and polynomial generators.

/-! ### §8.14. Modular categories -/

-- Lemma 8.14.1 · p. 227. Distinct ring characters are orthogonal for the
-- pairing obtained by summing over basis elements and their duals.
#check BasedRingData.character_orthogonality

-- Proposition 8.14.2 · p. 227. For modular C, S² = dim(C)E, where E is the permutation matrix for
-- dualizing simples. Pairing with the dimension character detects the vacuum. This proves the
-- matrix square and nonvanishing in any characteristic.
#check FusionCenter.sMatrix_dimension_sum_over
#check FusionCenter.sMatrix_square_over
#check FusionCenter.ribbonGlobalDimension_ne_zero_over

-- Remark 8.14.3 · p. 227. Invertibility of S thus forces dim(C) ≠ 0.
#check FusionCenter.ribbonGlobalDimension_ne_zero_over

-- Corollary 8.14.4 · p. 227. Verlinde's formula computes dim(C) N_YZ^W as ∑_X s_XY s_XZ
-- s_{X,W*}/dim(X). The dual label is on the output. The formula is valid in arbitrary
-- characteristic for an invertible categorical S-matrix.
#check FusionCenter.sMatrix_orthogonality_over
#check FusionCenter.categorical_verlinde_over

-- Corollary 8.14.5 · p. 228. Conjugation by the S-matrix simultaneously diagonalizes the fusion
-- matrices. With the corrected entries N^Z_{X,Y} = N_{ZX}^Y the book uses S⁻¹N^Z S. CatLib
-- places inputs in columns, transposing the matrix. Left multiplication by S and right
-- multiplication by its inverse diagonalize these matrices.
#check FusionCenter.sMatrix_mul_fusionMatrix_over
#check FusionCenter.fusionMatrix_conjugation_over

-- Proposition 8.14.6 · p. 228. For each simple X in a modular category, dim(C)/dim(X)² is an
-- algebraic integer. The quotient is a sum of products of integral row characters evaluated on
-- dual labels. The corrected (8.55) sums h_X(Y)h_X(Y*) over Y with X fixed.
#check FusionCenter.ribbonCodegree_isIntegral_over

-- Theorem 8.14.7 · p. 228. The S-entries of a modular category all belong to one cyclotomic field.
-- The book specifies ℂ here. A common multiple of the twist periods of the category and its center
-- gives a single primitive root for all entries.
#check FusionCenter.sMatrix_cyclotomic

/-! ### §8.15. Gauss sums and the central charge -/

-- Definition 8.15.1 · p. 229. Weight the squared simple dimensions by θ_X or its inverse, and sum
-- over all simple classes to obtain the positive or negative Gauss sum.
#check FusionCenter.positiveGaussSum
#check FusionCenter.negativeGaussSum
#check modularGaussSum

-- Example 8.15.2 · p. 229. For C(G,q), twists are q(g) and every simple has dimension one, giving
-- the group Gauss sums. The positive case is checked here.
#check PreMetricForm.pointedGaussSum

-- Lemma 8.15.3 · p. 229. The sum ∑_X θ_X dim(X)s_XY equals dim(Y) θ_Y⁻¹ τ⁺. This is the positive
-- Gauss sum identity for ribbon fusion categories over an algebraically closed field.
#check FusionCenter.positiveGaussSum
#check FusionCenter.sMatrix_positiveGaussSum

-- Proposition 8.15.4 · p. 230. For modular C the positive and negative Gauss sums multiply to
-- dim(C). Apply S twice to the twist-weighted dimension vector and take its vacuum entry. This
-- gives the product in arbitrary characteristic.
#check FusionCenter.negativeGaussSum
#check FusionCenter.positive_mul_negativeGaussSum

-- Equation (8.60), p. 230. After a complex embedding use the positive square root to define the
-- multiplicative central charge ξ = τ⁺/√dim(C). Hence ξ² = τ⁺/τ⁻. For a complex modular category
-- the norm of τ⁺ gives the denominator.
#check FusionCenter.multiplicativeCentralCharge
#check FusionCenter.gaussSum_norm
#check FusionCenter.multiplicativeCentralCharge_eq
#check FusionCenter.multiplicativeCentralCharge_norm

-- Corollary 8.15.5 · p. 230. In a modular category ∑_X θ_X⁻¹ dim(X)s_XY = dim(Y) θ_Y τ⁻. After
-- 8.15.4 one cancels the positive Gauss sum. The formula uses inverse twists directly.
#check FusionCenter.sMatrix_negativeGaussSum

/-! ### §8.16. Representation of the modular group -/

-- Equations (8.62)–(8.63). The generators s and t of SL₂(ℤ) satisfy s⁴ = 1 and (st)³ = s².
-- A pair in any group satisfying these relations determines a homomorphism from SL₂(ℤ).
#check ModularGroupPresentation.exists_hom

-- Theorem 8.16.1 · p. 231. With T the inverse-twist matrix, (ST)³ = τ⁻ S² and S⁴ = dim(C)² id; the
-- normalized matrices give a projective SL₂(ℤ)-representation. Both scalar identities hold over
-- the ground field. The projective action sends the generators to the Hopf-link and inverse-twist
-- classes. Dividing S by a square root of the dimension leaves its projective class unchanged.
#check FusionCenter.sMatrix_inverseTwist_sMatrix_over
#check FusionCenter.sMatrix_mul_inverseTwist_cube_over
#check FusionCenter.sMatrix_pow_four_over
#check FusionCenter.exists_ribbonProjectiveRepresentation_over

-- Remark 8.16.2 · p. 231. Dividing S by a square root of dim(C) gives s⁴ = 1 and (st)³ = ξ(C)⁻¹s².
#check FusionCenter.normalized_modular_relations

-- Remark 8.16.3 · p. 231. The modular representation factors projectively through SL₂(ℤ/Nℤ) for a
-- suitable N. Over ℂ the kernel contains the corresponding principal congruence subgroup.
#check FusionCenter.exists_ribbon_projective_congruence
#check FusionCenter.ribbon_projective_range_finite

-- Remark 8.16.4 · p. 231. The torus mapping class group is SL₂(ℤ); modular functors extend the
-- construction to higher genus.

/-! ### §8.17. Modular data -/

-- Definition 8.17.1 · p. 232. A modular datum consists of normalized symmetric S and twists T on a
-- finite pointed label set. Its normalized rows form a based ring, dimensions are invariant under
-- duality, and (ST)³ is a nonzero scalar times S² which commutes with T, with T₀ = 1.
#check ModularDatum
#check ModularDatum.vacuum_basis

-- Proposition 8.17.2 · p. 232. A modular category gives a modular datum on its simples with T_X =
-- θ_X⁻¹. Over the standing algebraically closed field of characteristic zero, the integral row
-- ring is the image of the Grothendieck ring under the Hopf-link characters. The matrix relations
-- and the agreement of twists are proved.
#check FusionCenter.modularDatumOfRibbon
#check FusionCenter.categorificationOfRibbon

-- Definition 8.17.3 · p. 232. A categorification is a realization of the datum's based ring by a
-- modular category matching the specified S and inverse twists.
#check ModularDatum.Categorification
#check ModularDatum.Categorification.modularFusionCategory

-- Theorem 8.17.4 · p. 232. For D = ∑ dᵢ², D ≠ 0 and S² = DE. The character values and D/dᵢ² are
-- algebraic integers, dimensions are totally real, D−1 is totally nonnegative, and normalized S is
-- totally unitary. The row ring gives integrality and the inverse table gives orthogonality.
-- Reality, the lower bound 1 and unitarity hold for every complex embedding of the algebraic
-- integers in the field, for either choice of square root.
#check ModularDatum.globalDimension_ne_zero
#check ModularDatum.sMatrix_square
#check ModularDatum.normalizedEntry_isIntegral
#check ModularDatum.codegree_isIntegral
#check ModularDatum.dimension_totallyReal
#check ModularDatum.globalDimension_totallyNonnegative
#check ModularDatum.normalized_totallyUnitary

/-! ### §8.18. The Anderson-Moore-Vafa property and Verlinde categories -/

-- §8.18.1 (pp. 233–235). The Anderson–Moore–Vafa property.

-- Theorem 8.18.1 · p. 233. The four-label equations relate powers of the twists
-- through the three ways to couple the simple objects. The ratio in the determinant calculation
-- on p. 233 is TₚT_q/Tₛ in the inverse-twist convention.
#check Vafa.category_equations

-- Corollary 8.18.2 · p. 234. In a premodular category the order of T divides
-- D^(5/2) in the algebraic integers. In the modular case the order of the normalized
-- Gauss sum divides 4·rank·D^(5/2). For (i) use the weighted Vafa equations for all
-- characters, pair the equations for i and i*, and sum by column orthogonality.
-- This avoids assuming D/dᵢ² integral, which fails already for the plane of Repℂ(S₃).
#check BasedRingData.exists_orthogonal_characters
#check Vafa.character_weighted_vafa
#check Vafa.character_twist_tmul
#check FusionTable.Laws.twistOrder_dvd_casimir_sq
#check CharacterProjector.dual_quotient_is_dimension
#check Vafa.period_of_codegrees
#check FusionCenter.character_casimir_eq_dualCodegree
#check FusionCenter.premodular_twistPeriod_divides_five_halves
#check FusionCenter.exists_premodular_twistMatrix_period
#check FusionCenter.twistOrder_divides_dimension_sq_mul_simple
#check FusionCenter.exists_twistMatrix_period
#check FusionCenter.modular_twistPeriod_divides_five_halves
#check FusionCenter.centralChargeOrder_divides_five_halves

-- Corollary 8.18.3 · p. 234. The multiplicative central charge of a modular category is a root of
-- unity. The determinant proof applies to either square root of the global dimension over the
-- ground field.
#check FusionCenter.normalizedGaussSum_isOfFinOrder

-- Example 8.18.4 · p. 234. For the Ising rules 1,χ,X with X² = 1+χ, S has rows (1,1,√2), (1,1,−√2),
-- (√2,−√2,0); the fermion's twist is −1.
#check Ising.ribbon
#check Ising.dimension_spin
#check Ising.twist_fermion
#check Ising.sMatrix_eq
#check Ising.S_eq_braiding_sum
#check Ising.S_squared
#check Ising.modular

-- §8.18.2 (pp. 235–237). Verlinde categories.

-- Example 8.18.5 · p. 235. The simply laced Verlinde formulas use q = exp(πi/ℓ) and compatible
-- fractional powers. The level alcove indexes the simples, and the Weyl sum gives S.
-- For sl₂ use Lusztig’s quantum group. At level k = ℓ − 2 the twist on V_m is q^{m(m+2)/2}.
-- The checks realize these sl₂ rules at every level by the complex recoupling model.
-- For each positive level the quotient by negligible divided-power intertwiners
-- at the standard parameter is tensor equivalent to that model. Here the twist
-- formula is for the recoupling category.
#check QuantumSL2.Weyl.exhaustive
#check QuantumSL2.Weyl.wall_isZero
#check QuantumSL2.Weyl.decomposition
#check QuantumSL2.Weyl.principal_tensor_equivalent
#check SlTwo.SU2.modular
#check SlTwo.SU2.rank
#check SlTwo.SU2.tensorLines
#check SlTwo.SU2.twist_line
#check SlTwo.twist_def

-- Exercise 8.18.6 · p. 236. Classify the pointed subcategory of the sl₂ Verlinde category by the
-- level modulo four. Compute S, identify the Weil representation and determine a congruence level.
-- The checks give the weight-indexed Hopf links and their sine normalization.
#check SlTwo.SU2.sMatrix_eq
#check SlTwo.SU2.normalizedS_eq

-- Exercise 8.18.7 · p. 236. For q² of order five, check that V₀ and V₂ at level three generate the
-- Yang–Lee rule X² = 1 + X for the two indicated choices of q.

-- Exercise 8.18.8 · p. 236. Determine when two level-k categories are tensor equivalent by testing
-- q′ = q or q⁻¹. The trace in the hint is Tr_L((φ*)⁻¹ ∘ φ).

-- Exercise 8.18.9 · p. 236. Quotient a spherical category by negligible morphisms. Determine its
-- simples and tensor structure, the conditions for fusion, and the examples from cyclic Sylow
-- groups, finite-dimensional nilpotent k[x]-modules, ℤ/p and primitive k[x]/(xᵖ). For the Taft
-- algebra use the pivotal element g, compare left and right negligibility and classify
-- indecomposables. The corrected based ring has basis uᵃ ⊗ Vⱼ in ℤ[ℤ/(2n)] ⊗ Ver_{n−2} with a ≡ j
-- mod 2. Compare with Verlinde categories and examine factorization via the stable category and
-- exactness. The checks cover the general spherical quotient.
#check PivotalStructure.semisimplification_isTensor
#check PivotalStructure.semisimplification_semisimple
#check PivotalStructure.semisimplification_fusion_iff

-- Remark 8.18.10 · p. 237. The section gives references for the related positive-characteristic
-- Verlinde construction.

/-! ### §8.19. A non-spherical generalization of the S-matrix -/

-- Definition 8.19.1 · p. 237. Normalize the mixed trace of the double braiding by the
-- negative dimension of X and the positive dimension of Y. On simples this value is
-- independent of the natural comparison with the double dual and of the representatives.
#check BraidedFusionTrace.normalizedS
#check BraidedFusionTrace.normalizedS_eq_loop
#check BraidedFusionTrace.normalizedS_choice
#check BraidedFusionTrace.normalizedS_congr

-- Definition 8.19.2 · p. 237. Nondegeneracy means that the normalized matrix
-- of mixed traces on simple classes is invertible. In characteristic zero this agrees with
-- triviality of the Müger center, as proved in 8.20.7.
#check IsMugerNondegenerate
#check normalizedSMatrix_isUnit_iff_muger
#check BraidedFusionTrace.normalizedSMatrix

-- Remark 8.19.3 · p. 238. In a ribbon fusion category the mixed-trace matrix agrees
-- entry by entry with the ribbon S-matrix divided by the two simple dimensions.
-- Its invertibility is equivalent to modularity.
#check BraidedFusionTrace.normalizedS_eq_normalizedRibbonMatrix
#check BraidedFusionTrace.normalizedS_isUnit_iff_modular

-- Remark 8.19.4 · p. 238. One comparison with the double dual makes all the
-- fusion-channel traces integral. A pivotal comparison gives the usual multiplicities.
-- The normalized coefficients are independent of the comparison.
#check BraidedFusionTrace.exists_comparison_integer_fusionTrace
#check BraidedFusionTrace.pivotal_fusionTrace
#check BraidedFusionTrace.normalizedFusion_choice

-- Lemma 8.19.5 · p. 238. The product of two normalized entries in a fixed row expands
-- with coefficients given by the normalized trace of the tensor defect on each multiplicity
-- space. Both the defect and the mixed trace use the same choice of ψ.
#check BraidedFusionTrace.normalizedFusion
#check BraidedFusionTrace.normalizedS_product

/-! ### §8.20. Centralizers and non-degeneracy -/

-- Definition 8.20.1 · p. 239. Centralizing means that crossing there and back gives the identity.
-- The full subcategory D′ tests this condition against every object of D.
#check Centralizes
#check Centralizes.symm
#check braidedCentralizer
#check le_braidedCentralizer_iff
#check Centralizes.of_mono_right
#check Centralizes.of_epi_right

-- Exercise 8.20.2 · p. 239. Prove that the tensor product of two commutative algebras centralizing
-- each other remains commutative.

-- Lemma 8.20.3 · p. 239. The average of the negative partial traces satisfies
-- H_U = id_U ⊗ H₁. Composing trace-dual inclusions and projections, then rotating them
-- by the two adjunctions, gives (8.75) with d⁺(X) and d⁺(Y). No pivot is required.
#check Semisimple.isotypicProjector_eq_traceDualBasis
#check Semisimple.averaging_local
#check ClosedSimpleClasses.partialTraceAverage_eq_unit

-- Remark 8.20.4 · p. 240. For graded spaces the averaging identity expresses invariance of counting
-- measure under translation.

-- Proposition 8.20.5 · p. 240. A simple lies in the centralizer exactly when its normalized
-- column is one on the subcategory. Outside the centralizer both weighted sums vanish.
-- Equation (8.77) holds in every characteristic. Total positivity in characteristic zero
-- ensures that the sum of squared norms inside the centralizer is nonzero.
#check ClosedSimpleClasses.weightedColumn_smul_monodromy
#check ClosedSimpleClasses.centralizes_iff_normalizedS_eq_one
#check ClosedSimpleClasses.weightedColumn_eq_zero_iff
#check ClosedSimpleClasses.weightedRow_eq_zero_iff

-- Example 8.20.6 · p. 241. In a pointed category, the centralizer of the subcategory indexed by H
-- is indexed by the orthogonal complement of H under the bicharacter.

-- Theorem 8.20.7 · p. 241. The normalized S-matrix restricted to the rows of D
-- has rank equal to the number of indecomposable D′-module components of C.
-- In particular, the full matrix is invertible exactly when the Müger center is Vec.
#check ClosedSimpleClasses.rank_restrictedSMatrix
#check muger_of_normalizedSMatrix_isUnit
#check normalizedSMatrix_isUnit_iff_muger

-- For the modular implication, testing against all simple representatives picks out the unit.
#check ModularFusionCategory.centralizes_simples_iff

-- Lemma 8.20.8 · p. 242. Simple objects in the same centralizer-module component
-- have the same normalized column on the subcategory. A centralizing tensor factor can
-- be removed from the monodromy. The trace on the simple quotient uses 1/d⁺(Z).
#check BraidedFusionTrace.normalizedS_eq_of_centralizing_quotient
#check ClosedSimpleClasses.normalizedS_eq_on_component

-- Lemma 8.20.9 · p. 242. Two restricted columns pair to zero under (8.79) exactly
-- when their simples lie in distinct centralizer-module components. The converse uses
-- the nonzero categorical dimensions in the sum over all second labels. The dimension in
-- the final calculation on p. 242 is dim(D).
#check ClosedSimpleClasses.columnForm_apply
#check ClosedSimpleClasses.sum_columnPair
#check ClosedSimpleClasses.columnForm_eq_zero_iff

-- Corollary 8.20.10 · p. 243. A fusion subcategory D is nondegenerate precisely when its
-- intersection with its ambient centralizer is Vec. The intersection is expressed as equality of
-- closed sets of simple classes with the unit subcategory.
#check ClosedSimpleClasses.nondegenerate_iff_inf_centralizer

-- Corollary 8.20.11 · p. 243. Invertibility of the full normalized matrix makes
-- its restricted rows independent. The number of centralizer-module components
-- is therefore the number of simple classes in the fusion subcategory.
#check ClosedSimpleClasses.card_centralizerComponents_of_isUnit

-- Proposition 8.20.12 · p. 243. For a braided fusion category the normalized S-matrix
-- is invertible exactly when its Müger center is Vec, equivalently when the canonical
-- functor from the Deligne product with its reverse braiding is an equivalence.
-- Full faithfulness reflects the isomorphism between the two lifts of a transparent simple.
#check normalizedSMatrix_isUnit_iff_muger
#check FusionCenter.muger_of_fullyFaithful_centerLift
#check FusionCenter.isFactorizable_iff_muger
#check FusionCenter.braidedDeligneFactorization

-- Corollary 8.20.13 · p. 243. The Drinfeld center of a fusion category is nondegenerate under the
-- chapter's characteristic-zero hypothesis. The proof gives triviality of the Müger center in the
-- standing characteristic-zero fusion setting.
#check FusionCenter.isMugerNondegenerate_center

-- Corollary 8.20.14 · p. 243. The center of a spherical fusion category is modular. The modular
-- structure combines the canonical ribbon center with nondegeneracy over the standing field.
#check FusionCenter.ribbonCenterOfSpherical
#check SphericalFusionCategory.modularCenterOver

-- Example 8.20.15 · p. 243. The quantum double of a complex semisimple Hopf algebra has modular
-- representation category.

-- Proposition 8.20.16 · p. 244. Over an algebraically closed field of any characteristic,
-- invertibility of the mixed-trace S-matrix forces dim(C) ≠ 0. Two columns pair to
-- zero off the diagonal and to dim(C)/|Y|² on it, with the corrected normalization.
-- Pairing with the unit gives the weighted column sum.
#check BraidedFusionTrace.categoricalDim_ne_zero_of_normalizedSMatrix_isUnit
#check BraidedFusionTrace.normalizedS_orthogonality
#check BraidedFusionTrace.normalizedS_weighted_sum

-- Corollary 8.20.17 · p. 244. A semisimple and cosemisimple finite-dimensional Hopf algebra
-- has nonzero Tr(S²). The forward implication of the integral criterion works over every field,
-- using the alternative proof in Remark 8.20.18.
#check IntegralPairing.larson_radford

-- Remark 8.20.18 · p. 244. For integrals normalized by λ(I) = 1, Tr(S²) is ε(I)λ(1). Here I belongs
-- to H and λ belongs to H*.
#check IntegralPairing.trace_antipode_sq

/-! ### §8.21. Dimensions of centralizers -/

-- Theorem 8.21.1 · p. 244. The weighted column sums give the categorical dimension
-- identity (8.80), hence (8.81). A subcategory containing the ambient Müger center
-- equals its double centralizer.
#check ClosedSimpleClasses.categoricalDim_eq_intrinsic
#check ClosedSimpleClasses.categoricalDim_inf_centralizer_mul
#check ClosedSimpleClasses.categoricalDim_mul_centralizer
#check ClosedSimpleClasses.doubleCentralizer_of_contains_center

-- Corollary 8.21.2 · p. 245. For any fusion subcategory D, its double centralizer equals the join
-- of D and the symmetric center C′. The join with the ambient Müger center is essential in a
-- degenerate category.
#check ClosedSimpleClasses.doubleCentralizer

-- Corollary 8.21.3 · p. 245. In a braided fusion category in characteristic zero,
-- dim(A)dim(B) = dim(A∨B)dim(A∩B). The positive embedding in the Drinfeld center
-- removes the nondegeneracy hypothesis from the intermediate formula.
#check ClosedSimpleClasses.categoricalDim_mul_eq_sup_mul_inf_of_nondegenerate
#check ClosedSimpleClasses.categoricalDim_mul_eq_sup_mul_inf

-- Theorem 8.21.4 · p. 245. If K is nondegenerate, multiplication gives a braided
-- equivalence K ⊠ K′ ≃ C on the componentwise braided Deligne product. The centralizer
-- K′ is nondegenerate exactly when C is.
#check ClosedSimpleClasses.mugerBraidedEquivalence
#check ClosedSimpleClasses.mugerBraidedEquivalenceExterior
#check ClosedSimpleClasses.nondegenerate_centralizer_iff

-- Theorem 8.21.5 · p. 246. The centralizer dimension formula for Frobenius–Perron dimensions is
-- FPdim(D)FPdim(D′) = FPdim(C)FPdim(D∩C′). The intersection term is retained for a possibly
-- degenerate ambient category.
#check ClosedSimpleClasses.fpDim_mul_centralizer

-- Lemma 8.21.6 · p. 246. If each simple of A commutes up to isomorphism with
-- each simple of B, then FPdim(A)FPdim(B) = FPdim(A∨B)FPdim(A∩B).
-- The regular-element proof works without an ambient braiding.
#check ClosedSimpleClasses.CommutesOnSimples
#check ClosedSimpleClasses.fpDim_mul_eq_sup_mul_inf_of_commute

-- Corollary 8.21.7 · p. 247. In the nondegenerate case FPdim(D)FPdim(D′) = FPdim(C). Triviality of
-- the ambient Müger center removes the intersection factor.
#check ClosedSimpleClasses.fpDim_mul_centralizer_of_ambient_nondegenerate

/-! ### §8.22. Projective centralizers -/

-- Lemma 8.22.1 · p. 247. Fix a nonzero object X (hx : ¬ IsZero X).
-- (i) Tensor products multiply the monodromy scalars. (ii) Duals invert them.
-- (iii) The direct sum of the scalar sectors is a fusion subcategory.
-- We add the nonzero hypothesis to the printed lemma for the direct sum
-- in (8.93). The tensor product and duality statements hold for all X.
#check ScalarMonodromy.tensor_right
#check ScalarMonodromy.dual_right
#check scalarMonodromyClasses
#check scalarMonodromyGrading
#check exists_scalarMonodromyGrading

-- Remark 8.22.2 · p. 247. The degree-λ objects are exactly the λ-sector.
-- The grading requires X ≠ 0 because otherwise every sector contains the unit.
#check scalarMonodromyGrading_component
#check ScalarMonodromy.of_isZero_left
#check exists_scalarMonodromyGrading_iff

-- Definition 8.22.3 · p. 247. For simple objects the double braiding must be a nonzero scalar. For
-- arbitrary objects this condition is tested separately on pairs of simple constituents.
#check HasScalarDoubleBraiding
#check ProjectivelyCentralizes

-- Definition 8.22.4 · p. 247. The projective centralizer tests all objects of
-- the chosen full subcategory and is itself a fusion subcategory.
#check projectiveCentralizer
#check projectiveCentralizerClasses_property

-- Proposition 8.22.5 · p. 248. For simple X,Y projective centralization is equivalent
-- both to centralizing Y ⊗ Y* and to X ⊗ X* centralizing Y.
#check hasScalarDoubleBraiding_iff_centralizes_tensor_dual
#check ProjectivelyCentralizes.symm
#check projectivelyCentralizes_iff_centralizes_adjoint

-- Proposition 8.22.6 · p. 248. The projective centralizer of K equals (K_ad)′
-- and the commutator subcategory of K′.
#check braidedCentralizer_adjoint_eq_projective
#check braidedCentralizer_adjoint_eq_commutator

-- Corollary 8.22.7 · p. 248. The adjoint subcategory of K′ centralizes the
-- commutator of K. In a nondegenerate ambient category this inclusion is equality.
#check adjoint_centralizer_le_centralizer_commutator
#check adjoint_centralizer_eq_centralizer_commutator

-- Corollary 8.22.8 · p. 248. In a nondegenerate braided fusion category the
-- pointed and adjoint subcategories are mutual centralizers.
#check commutator_trivial_eq_pointed
#check adjoint_pointed_centralizers

-- Lemma 8.22.9 · p. 249. Double braiding gives a homomorphism from invertible
-- simple classes to tensor automorphisms of the identity. Its component satisfies
-- the coevaluation formula (8.95) and it is an isomorphism in the nondegenerate case.
#check TensorIdentityAut.monodromyHom
#check TensorIdentityAut.ofInvertible_coevaluation
#check TensorIdentityAut.monodromyEquiv
#check TensorIdentityAut.monodromyEquiv_spec

/-! ### §8.23. De-equivariantization -/

-- Proposition 8.23.1 · p. 249. A G-action on C gives a canonical braided lift of Rep(G) → Cᴳ into
-- Z(Cᴳ); forgetting to C takes the embedded representations into the trivial subcategory Vec. The
-- underlying object is the finite copower of the unit by the representation. The frame identifies
-- the action and tensor constraints.
#check EquivariantObject.RegularRep.functor
#check EquivariantObject.RegularRep.functorBraided
#check EquivariantObject.RegularRep.frame
#check EquivariantObject.RepFrame.underlyingFullyFaithful

-- Remark 8.23.2 · p. 250. The resulting symmetric fiber functor on Rep(G) is isomorphic to the
-- usual forgetful functor.

-- Theorem 8.23.3 · p. 250. A braided lift of Rep(G) to Z(D) whose underlying
-- functor is fully faithful realizes D as the equivariantization of a fusion category.
-- The constants in the regular function algebra split inside D, which forces
-- the group order to be invertible in k. Descent applies to its category of modules. With
-- the book’s inward half-braiding, the left action uses γ_N⁻¹ to move A past N.
#check Deequivariantization.card_ne_zero_of_fullyFaithful
#check Deequivariantization.moduleFusion
#check Deequivariantization.exists_monoidal_recovery
#check Deequivariantization.centralRecoverySquare

-- Definition 8.23.4 · p. 250. The de-equivariantization D_G is the category of right modules
-- over the image of the function algebra kᴳ. Right translations give the action on modules.
#check Deequivariantization.algebra
#check Deequivariantization.Modules
#check Deequivariantization.action
#check Deequivariantization.moduleTensor

-- Remark 8.23.5 · p. 250. With their action and central embedding data included, equivariantization
-- and de-equivariantization are mutually inverse up to equivalence.
#check Deequivariantization.recovery
#check EquivariantObject.recovery
#check EquivariantObject.recoveryActionIso_monoidal

-- Definition 8.23.6 · p. 251. Under a braided action the equivariant category inherits
-- the braiding, and the canonical copies of Rep(G) centralize every equivariant object.
#check IsBraidedGroupAction
#check IsBraidedGroupAction.braidedFunctor
#check EquivariantObject.braidingIso
#check EquivariantObject.RegularRep.transparent

-- Example 8.23.7 · p. 251. A quadratic form descends along G → G/H if H is isotropic and in the
-- radical of the polarized pairing.

-- Proposition 8.23.8 · p. 251. A braided fully faithful copy of Rep(G) in the
-- Müger center makes the de-equivariantization braided fusion. Its crossing on the
-- relative tensor product satisfies (8.100), and the free-module functor is braided. In the
-- descent diagrams cross M with N ⊗ A and use ρ_N ∘ c_{A,N} as the left action.
#check Deequivariantization.braidedFusion
#check RightModules.quotient_braiding_of_transparent
#check RightModules.freeBraidedOfTransparent

-- Exercise 8.23.9 · p. 252. Find a finite abelian cover of a pre-metric group on which the
-- pulled-back quadratic form is the diagonal of a bicharacter.

-- Example 8.23.10 · p. 252. For a pointed pre-metric group the quotient by an isotropic subgroup of
-- the radical models this braided de-equivariantization.

-- Proposition 8.23.11 · p. 252. Rep(G) embeds as a braided tensor subcategory
-- of Z(C), and its centralizer consists of the objects with neutral carrier.
-- With Mathlib's left representations the forward crossing uses ρ(g⁻¹) and
-- its inverse uses ρ(g), reversing the displayed convention in (8.103).
-- Restriction to Z(C₁) factors through the de-equivariantization by the function
-- algebra on G. The descended functor is braided and dominant. Equality of
-- global FP dimensions then gives a linear braided tensor equivalence.
#check FusionGrading.representationBraided
#check FusionGrading.representationFullyFaithful
#check FusionGrading.centralizes_all_representations_iff
#check FusionGrading.neutralDescentFreeIso
#check FusionGrading.neutralDescent_dominant
#check FusionGrading.neutralDescent_globalFPDim
#check FusionGrading.neutralCenterEquivalence

-- Corollary 8.23.12 · p. 253. For a faithful G-grading, the categorical
-- dimension of Z(C) is |G|² times the categorical dimension of Z(C₁).
-- Centralizing Rep(G) gives one factor |G| and de-equivariantizing it gives
-- the other by 8.23.11. This proof needs no pivotal structure on C.
-- The formula dim(C) = |G| dim(C₁) also follows independently by sphericalization.
#check FiniteGroupRepresentations.globalCategoricalDim
#check Deequivariantization.categoricalDim_eq_card_mul_modules
#check FusionGrading.categoricalDim_center_eq_card_mul_neutralCarriers
#check FusionGrading.centerCategoricalDim_eq_card_sq_mul_neutral
#check FusionGrading.centerCategoricalDim_of_faithful
#check FusionGrading.categoricalDim_eq_card_mul_neutral

-- Corollary 8.23.13 · p. 253. Equivariantization multiplies the intrinsic dimension
-- of the center by |G|². The equivariant center Z(C)ᴳ embeds in Z(Cᴳ) as the
-- centralizer of Rep(G). The centralizer formula supplies one factor |G| and
-- equivariantization supplies the other. This argument also applies to the
-- order-two action used in the proof of 9.3.4.
#check EquivariantObject.centerCategoricalDim_eq_card_sq_mul
#check EquivariantObject.centerCategoricalDim_of_action

/-! ### §8.24. Braided G-crossed categories -/

-- Definition 8.24.1 · p. 253. A G-crossed braiding uses a grading, a
-- conjugation-compatible G-action and isomorphisms X ⊗ Y ≅ T_g(Y) ⊗ X for homogeneous X of degree
-- g, satisfying equivariance and both crossed hexagons. In (8.105) the inverse tensorator
-- acts on T_h(Y) and X.
#check CrossedBraiding
#check CrossedBraiding.translate
#check CrossedBraiding.cross
#check CrossedBraiding.equivariance
#check CrossedBraiding.hexagon_forward
#check CrossedBraiding.hexagon_reverse

-- Remark 8.24.2 · p. 254. The neutral component is braided and G acts there by braided
-- equivalences. The check constructs the neutral braiding.
#check CrossedBraiding.neutralBraided

-- Theorem 8.24.3 · p. 255. Equivariantization of a braided G-crossed
-- fusion category gives a braided category with a marked copy of Rep(G).
-- Conversely the Galois algebra determines one twisted-local degree per simple.
-- The two pseudofunctors preserve the fixed group and marking. Both composites
-- are equivalent to the identity, including on functors and transformations.
#check CrossedBraiding.gauging
#check CrossedBraiding.gaugedFusion
#check CrossedBraiding.gaugedRepBraided
#check CrossedBraiding.gaugedRepFullyFaithful
#check CrossedBraiding.crossingEntry_gauging
#check CrossedBraiding.gauging_injective
#check CrossedBraiding.ofCentralSupport
#check CentralSquare.recoveryIso_monoidal
#check GaloisAlgebra.twistedCrossingIso
#check GaloisAlgebra.exists_twistedLocalGrading
#check GaloisAlgebra.exists_crossedBraiding_of_simple_charges
#check GaloisAlgebra.existsUnique_twistedLocal
#check GaloisAlgebra.comparison_braided_of_quotient
#check Deequivariantization.exists_crossed_recovery
#check Deequivariantization.exists_gaugedRepIso
#check CrossedBraiding.PreservesGauging.component
#check CrossedBraiding.PreservesGauging.cross
#check CrossedBraiding.exists_crossed_equivalence
#check CrossedBraiding.CrossedEquivalence.exists_marked_equivalence
#check Gauging.Marked.IsReduction.congr
#check Gauging.isReduction_deequivariantize
#check Gauging.equivariantize_deequivariantize
#check Gauging.deequivariantize_equivariantize
#check Gauging.correspondence
#check Gauging.bicategoricalCorrespondence
#check Gauging.ungaugingMapIso

-- Remark 8.24.4 · p. 256. The equivariantization is nondegenerate exactly when the neutral
-- component is nondegenerate and the grading faithful.
#check CrossedBraiding.gauging_nondegenerate_iff

/-! ### §8.25. Braided Hopf algebras, Nichols algebras, pointed Hopf algebras -/

-- §8.25.1 (p. 256). For an internal bialgebra the coproduct is multiplicative into the tensor
-- product algebra with the crossing between the middle factors. A Hopf algebra also has a
-- convolution antipode. The checks specialize these laws to left-left Yetter–Drinfeld modules.
#check YetterDrinfeld.BraidedHopfAlgebra
#check YetterDrinfeld.BraidedHopfAlgebra.comul_mul
#check YetterDrinfeld.BraidedHopfAlgebra.antipode_mul_id

-- Exercise 8.25.1 · p. 256. Use R⁻¹ to define the coproduct on B # H and prove the ordinary
-- bialgebra or Hopf algebra axioms for this smash product.

-- Example 8.25.2 · p. 257. Over kG, Yetter–Drinfeld modules are G-graded G-modules with
-- conjugation-equivariant grading, giving the explicit coproduct of the bosonization on p. 257.

-- Theorem 8.25.3 · p. 257. For a split Hopf projection A → K, its coinvariants
-- B form a braided Hopf algebra in left-left Yetter–Drinfeld modules. Multiplication
-- gives a Hopf isomorphism B # K ≅ A. The action, coaction, braided multiplication
-- law, two antipode identities and the smash coproduct use no dimension bound. The projection
-- onto B is p(a) = ∑ a₁ i(S(π(a₂))) for the inclusion i.
#check RadfordBiproduct.projection_apply
#check RadfordBiproduct.braidedHopfAlgebra
#check RadfordBiproduct.normalForm_mul
#check RadfordBiproduct.normalForm_comul
#check RadfordBiproduct.bosonizationEquiv
#check RadfordBiproduct.bosonizationEquiv_pure
#check RadfordBiproduct.bosonization_antipode

-- On T(V) take the generators to be primitive. For G-graded V the bosonization has Δ(v) = v ⊗ 1 +
-- g⁻¹ ⊗ v for v of degree g in the book’s convention. It is pointed, but its tensor grading need
-- not be coradical. For the trivial group a nonzero commutator xy − yx of generators is primitive
-- in degree two.

-- Exercise 8.25.4 · p. 257. Take V = ⨁ₕ Prim_{1,h}(H), with Δx = 1 ⊗ x + x ⊗ h in degree h and
-- conjugation action. Show that for H generated by grouplikes and skew primitives the map T(V) # kG
-- → H fixing G and sending the copy of x to xh⁻¹ is a surjective Hopf map.

-- Proposition 8.25.5 · p. 258. For a pointed Hopf algebra A, the coradical
-- filtration gives a graded Hopf algebra with the same group of grouplikes.
-- Project to degree zero and apply Radford's theorem. The coinvariants are
-- a braided Hopf algebra and their biproduct with the group algebra is gr(A).
#check IsPointedCoalgebra.associatedGraded
#check IsPointedCoalgebra.coradicalGrading_stage
#check IsPointedCoalgebra.associatedGradedLayer
#check IsPointedCoalgebra.associatedGraded_pointed
#check IsPointedCoalgebra.associatedGraded_coradical
#check IsPointedCoalgebra.associatedGradedGroup
#check IsPointedCoalgebra.associatedGradedProjection_split
#check IsPointedCoalgebra.associatedGradedBraidedHopf
#check IsPointedCoalgebra.associatedGradedBosonization
#check RadfordBiproduct.pointedBraidedHopfAlgebra
#check RadfordBiproduct.pointedBosonizationEquiv

-- Exercise 8.25.6 · p. 258. Check the split projection and Radford decomposition of the associated
-- graded pointed Hopf algebra in 8.25.5.
#check IsPointedCoalgebra.associatedGradedProjection_split
#check IsPointedCoalgebra.associatedGradedBosonization

-- Exercise 8.25.7 · p. 258. Tensor the factors of the canonical algebra to obtain an internal Hopf
-- algebra. Identify the braided dual H* for Rep(H) and the modified quantum function algebra in the
-- type I example.

-- Remark 8.25.8 · p. 258. Tensoring the factors of the canonical algebra may fail to preserve its
-- internal commutativity because the tensor functor need not be braided.

-- §8.25.2 (pp. 258–259). Classifying pointed Hopf algebras first requires finding the coradically
-- graded biproducts B # kG, then classifying liftings with that associated graded algebra.
-- Generation by grouplikes and skew primitives makes B a quotient of T(B[1]).

-- Proposition 8.25.9 · p. 259. Summing all candidates gives the greatest
-- homogeneous two-sided ideal in tensor degrees ≥ 2 satisfying the coproduct
-- condition. The same construction gives the greatest internal Hopf ideal
-- once the tensor algebra has its braided Hopf structure. The free braided
-- Hopf structure itself is the construction preceding the proposition.
#check YetterDrinfeld.exists_largest_tensorCoproductIdeal
#check YetterDrinfeld.BraidedHopfAlgebra.exists_largest_tensorIdeal

-- Remark 8.25.10 · p. 259. This largest ideal can be zero.

-- Definition 8.25.11 · p. 259. The Nichols algebra B(V) is the quotient by that largest ideal.
-- Given the braided Hopf structure on T(V), the checks build the underlying quotient algebra,
-- prove injectivity on V, and obtain a surjection from every eligible quotient. In particular a
-- finite-dimensional candidate suffices. Transport of the braided Hopf structure to the quotient
-- and the assertion of equality for finite-dimensional quotients in the abelian case are separate.
#check YetterDrinfeld.BraidedHopfAlgebra.nicholsIdeal_isGreatest
#check YetterDrinfeld.BraidedHopfAlgebra.NicholsAlgebra
#check YetterDrinfeld.BraidedHopfAlgebra.nicholsProjection
#check YetterDrinfeld.BraidedHopfAlgebra.nicholsProjection_eq_iff
#check YetterDrinfeld.BraidedHopfAlgebra.nicholsProjection_ι_injective
#check YetterDrinfeld.BraidedHopfAlgebra.toNichols_surjective
#check YetterDrinfeld.BraidedHopfAlgebra.finiteDimensional_nicholsAlgebra

-- Exercise 8.25.12 · p. 259. For a cyclic group and a homogeneous line, determine the Nichols
-- algebra and identify the Taft bosonization at primitive order. Study rigidity and generalized
-- Taft liftings. In (v) classify simple H(q,n)-modules and show that H(q,n)* is not pointed.

-- Exercise 8.25.13 · p. 260. For odd n > 1 and weights q² and q⁻² in degree K, compute the
-- n²-dimensional Nichols algebra with eⁿ = fⁿ = 0 and ef = q²fe. Identify its bosonization with
-- gr(u_q(sl₂)) and classify its nontrivial lifting.

-- Exercise 8.25.14 · p. 260. Extend the preceding cyclic examples to the infinite cyclic group and
-- arbitrary nonzero q.

-- Exercise 8.25.15 · p. 260. For the sign action in odd degree show that the Nichols algebra is
-- exterior and that the bosonization has dimension 2^(dim V + 1).

-- Example 8.25.16 · p. 260. For diagonal Cartan data the finite-type criterion uses the
-- root-of-unity hypotheses and −n < aᵢⱼ for i ≠ j, so the braiding determines the off-diagonal
-- entries. For symmetric Cartan data B(V) is finite dimensional exactly when A is positive
-- definite. Its bosonization gives the positive quantum Borel with Eᵢ = Kᵢeᵢ.

/-! ### §8.26. Bibliographical notes -/

-- Historical sources for braided structures, centralizers and modular data.

/-! ### §8.27. Other results -/

-- §8.27.1 (pp. 262–263) gives the Witt relation by requiring one category times the reverse
-- of the other to be a Drinfeld center. Each class has a unique completely anisotropic
-- representative. This excludes nontrivial connected étale algebras, with Hom(1,A) = k.
-- The maximal étale algebra in the construction must also be connected.
#check IsCompletelyAnisotropic
#check Witt.exists_anisotropic_reduction
#check Witt.class_eq_iff_isCenter
#check Witt.class_eq_iff_stablyEquivalent
#check Witt.exists_unique_anisotropic

-- §8.27.2 (pp. 263–264) identifies the Brauer–Picard group with braided autoequivalences of the
-- center. For finite tensor categories over an algebraically closed field, center transport
-- gives a group isomorphism on Morita classes. Multiplication uses the relative tensor
-- product. The orthogonal group calculation for the pointed examples is separate.
#check InvertibleBimoduleClass.centerTransport
#check InvertibleBimoduleClass.IsProduct.centerAction_eq
#check MoritaClasses.brauerPicard
#check MoritaClasses.mul_of_product

-- Related result of Kong and Zheng. For finite bimodule categories the endomorphism
-- categories compose over the center of the middle finite multitensor category when
-- it is indecomposable. In characteristic zero, between nonzero indecomposable
-- multifusion categories, closed center pairs classify nonzero finite semisimple
-- bimodule categories. Both statements assume an algebraically closed field.
#check FiniteBimoduleCategory.endTensorProduct
#check FiniteBimoduleCategory.endTensorProduct_unique
#check FiniteSemisimpleBimoduleCategory.centerPairEquiv

-- §8.27.3 (pp. 264–265). For E maximal Tannakian in C, de-equivariantize E′ by E.
-- The core is independent of E and weakly anisotropic. The ordinary, super and Ising types
-- are distinguished by C′ and the symmetric center of C_pt. For ordinary and super types
-- the pointed and simple factors are unique, using products over Vec or sVec respectively.

-- §8.27.4 (pp. 265–266) describes group extensions by homotopy classes of maps into the
-- Brauer–Picard classifying space, with obstruction and torsor descriptions of the data.
-- An existing faithful grading supplies the lift and vanishing of both obstructions.
-- Conversely, when O₃ vanishes one can choose binary products realizing associative comparisons
-- on the center. Pointed maps classify marked graded extensions. In the crossed braided
-- case the target is the Picard space of the chosen braided neutral category.
#check FusionGrading.componentCenterLift
#check FusionGrading.component_obstruction₃_eq_zero
#check FusionGrading.component_obstruction₄_eq_zero
#check PicardMultiplication.exists_realization_of_obstruction₃_eq_zero
#check FusionGrading.extensionClassification
#check crossedExtensionClassification
#check PicardModule.picard_equivalent_braidedAutGroupoid

-- Fix an action of a finite group G by braided tensor autoequivalences of a nondegenerate
-- braided fusion category over an algebraically closed field k of characteristic zero.
-- A marked crossed extension realizing the action exists precisely when the pullback of
-- the fourth k-invariant vanishes. Then the classes over this action form an H³(G,kˣ)-torsor.
#check BraidedAut.nonempty_liftedExtension_iff_fourthKInvariant
#check BraidedAut.fourthObstructionULift_eq_pullback
#check BraidedAut.fourth_obstruction_classification_ulift
#check LiftedExtension.exists_torsor
#check LiftedExtension.existsUnique_twist

-- §8.27.5 (p. 266). For SLₙ the representation and Verlinde rings are categorified by
-- quantum groups up to cocycle twisting of the associator. The check gives the sl₂
-- Verlinde realization at all levels.
#check SlTwo.SU2.realization

-- §8.27.6 (pp. 266–268) describes the modular representation categories of suitable vertex
-- operator algebras.

-- §8.27.7 (pp. 268–270) identifies the monodromy of the
-- Knizhnik–Zamolodchikov equations with the braid action from quantum groups. The associator
-- lies in the diagonal invariants of U(𝔤)^{⊗3}[[ℏ]]. The braiding is σ ∘ exp(ℏt/2), and tᵢⱼ acts
-- in factors i and j of the tensor power of V.

-- §8.27.8 (p. 270). The property F conjecture says braid group images on every tensor
-- power of every object are finite exactly when the category is weakly integral.

-- §8.27.9 (pp. 270–272) extends ribbon link invariants to modular functors and 3-manifold
-- invariants. Color each link component independently and weight each tuple by the product of
-- the simple dimensions. A cobordism S₁ → S₂ has oriented boundary S₂ − S₁. The checks give
-- the state-space dimension and the normalization under a surgery blow-up.
#check ModularFunctor.surfaceBlock_verlinde
#check FusionCenter.surgeryScalar_blowup

-- §8.27.10 (p. 272) gives the congruence subgroup theorem for the modular
-- representation and the finiteness of modular categories of fixed rank.
-- Higher Frobenius–Schur indicators record the cyclic action on Hom(1, X^{⊗n}).
-- CatLib proves the congruence and finiteness statements for complex modular categories.
#check FusionCenter.ribbon_projective_gamma_le_ker_iff
#check finite_modular_family_of_rank_le
-- Related consequences at bounded rank, including the based rings of prime modular categories.
#check CrossedBraiding.exists_bound
#check RibbonStructure.IsPrimeModular.wzw_classification

-- §8.27.11 (pp. 272–273) describes modular invariants via matrices commuting with the modular
-- representation. The entries are nonnegative integers, with vacuum multiplicity one.

-- §8.27.12 (pp. 273–274) relates modular categories to character sheaves.

-- §8.27.13 (p. 274) discusses braid statistics of anyons.

-- §8.27.14 (p. 274) relates classification of pointed finite tensor categories to basic
-- quasi-Hopf algebras up to twist. Here basic means that every simple module has dimension one.

end Chapter08

end books.Etingof_Tensor_Categories
