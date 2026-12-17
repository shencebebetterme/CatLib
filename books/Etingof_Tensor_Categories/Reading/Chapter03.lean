/-
Copyright (c) 2026 Ce Shen.
Authors: Ce Shen
Created: 2026-12-06 19:14:56 +08:00
-/
module

public import CatLib.FusionRing.FinitePositiveModules
public import CatLib.FusionRing.PositiveBasisModules
public import CatLib.FusionRing.Dimension.SmallDimensions
public import CatLib.FusionRing.Grading.AdjointComponents
public import CatLib.FusionRing.Grading.WeakIntegralGrading
public import CatLib.FusionRing.Grading.IndexTwoGrading
public import CatLib.FusionRing.Dimension.PositiveModulePerron
public import CatLib.FusionRing.Dimension.FPDimFunctoriality
public import CatLib.FusionRing.Dimension.PositiveDimensionSums
public import CatLib.FusionRing.Grading.GradedFPDimension
public import CatLib.FusionRing.Dimension.FPDimIntegrality
public import CatLib.FusionRing.Dimension.RegularCharacter
public import CatLib.LinearAlgebra.PerronFrobenius
public import CatLib.FusionRing.Dimension.FPDimAnti
public import CatLib.LinearAlgebra.PositiveTraceDecomposition
public import CatLib.FusionRing.ComplexBasedRing
public import CatLib.LinearAlgebra.PositiveTrace
public import CatLib.FusionRing.BasedRingTrace
public import CatLib.FusionRing.Dimension.Perron
public import CatLib.FusionRing.Dimension.RegularElements
public import CatLib.FusionRing.Grading.UniversalGrading
import Mathlib.GroupTheory.IndexNormal
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

namespace books.Etingof_Tensor_Categories

open CatLib

/-! ## Chapter 3. ℤ₊-rings -/
section Chapter03

/-! ### §3.1. Definition of a ℤ₊ -ring -/

-- Definition 3.1.1 · p. 49. An integral basis has nonnegative multiplication constants. The
-- identity must have nonnegative coordinates. EGNO call the basis unital when it contains the
-- identity.
#check PositiveBasis
#check PositiveBasis.IsUnital

-- Remark 3.1.2 · p. 49. Every ℤ₊-ring has a multiplicative identity. Unitality here is a condition
-- on its coordinates.

-- Definition 3.1.3 · p. 49. The involutive basis permutation extends to a ring anti-isomorphism.
-- Summing the coordinates on the support of 1 pairs dual basis vectors with value one and all other
-- pairs with zero.
#check BasedRingData
#check PositiveBasis.tau

-- Proposition 3.1.4 · p. 49. In every ℤ₊-ring, each basis vector occurring in 1 has
-- coefficient one. The proof works for infinite bases and uses only positivity.
#check PositiveBasis.unit_coeff_eq_one

-- Exercise 3.1.5 · p. 49. The unit summands in a positive ring are orthogonal idempotents. In a
-- based ring the involution fixes them. Show also that a given positive basis admits at most one
-- based-ring duality.

-- Proposition 3.1.6 · p. 49. The coefficient of k* in ij equals that of i* in jk. Applying the
-- identity twice gives the third cyclic ordering.
#check BasedRingData.coeff_cyclic

-- Definition 3.1.7 · p. 50. Finite rank gives a multifusion ring. A fusion ring also has 1 in the
-- distinguished basis.
#check BasedRingData.IsMultifusion
#check BasedRingData.IsFusion

-- Proposition 3.1.8 · p. 50. In a finite-rank based ring, summing bᵢ x bᵢ* over the basis gives a
-- central element for every x.
#check BasedRingData.centralAverage_mem_center

-- Example 3.1.9 · pp. 50–51. (i) Matrix units with transpose give a multifusion ring,
-- with diagonal units and fusion only in size one. (ii) In ℤ[G], inversion gives the
-- dual, and finite G gives a fusion ring.
#check groupRingBased
#check groupRing_isFusion
-- (iii) A class sum pairs with its inverse with weight the class size. See §3.8.
-- (iv) Complex representation rings of finite groups are commutative fusion rings. For
-- abelian G this is ℤ[Ĝ]. For S₃ one has χ² = 1, χV = V and V² = 1 + χ + V.
-- (v) Over ℝ the rotation representation of C₃, and in characteristic two the simple
-- plane of S₃, give multiplicity greater than one for the unit in V ⊗ V*.
-- (vi) Compact Lie groups and reductive complex algebraic groups give unital based rings.
-- For SU(2) and SL₂(ℂ), see the Clebsch–Gordan rule in 4.9.3.
-- (vii) Yang–Lee has X² = 1 + X. (viii) Ising has χ² = 1, χV = V and V² = 1 + χ.
-- Both have trivial involution. For their realizations see §4.10.

/-! ### §3.2. The Frobenius-Perron theorem -/

-- Theorem 3.2.1 · p. 51. A nonnegative matrix has a nonnegative eigenvector at the
-- spectral radius. For a strictly positive matrix the Perron root is algebraically simple
-- and every other complex eigenvalue has strictly smaller modulus.
#check perronFrobenius
#check spectralRadius_eq_of_positive_vector

/-! ### §3.3. The Frobenius-Perron dimensions -/

-- Definition 3.3.1 · p. 53. Transitivity means that any basis vector can be reached from any other
-- by multiplying by a suitable basis vector on either prescribed side.
#check PositiveBasis.IsTransitive

-- Exercise 3.3.2 · p. 53. Every unital based ring is transitive, by taking constituents of X*Z and
-- ZX*.
#check BasedRingData.isTransitive_of_unital

-- Definition 3.3.3 · p. 53. On a finite transitive unital basis, FPdim is the additive extension of
-- the spectral radius of left multiplication by each basis vector.
#check PositiveBasis.fpDim
#check Algebra.leftMulMatrix_eq_repr_mul

-- Proposition 3.3.4 · p. 53. Each basis FP dimension is an algebraic integer at least
-- one, and bounds the modulus of every complex root of its minimal polynomial over ℚ.
#check PositiveBasis.fpDim_basis_integral_conjugates

-- Remark 3.3.5 · p. 53. Every element of the integral ring has algebraic integer
-- FP dimension, including virtual differences of basis elements.
#check PositiveBasis.fpDim_integral

-- Proposition 3.3.6 · p. 53. The Frobenius–Perron dimensions form the unique character
-- nonnegative on the basis. The positive two-sided regular vector spans the common complex
-- eigenspace, and the dimension of each positive element is its spectral radius.
#check PositiveBasis.fpDimRingHom
#check PositiveBasis.fpDim_basis_pos
#check PositiveBasis.eq_fpDim_of_nonnegative
#check PositiveBasis.exists_unique_complex_regular
#check PositiveBasis.fpDim_eq_spectralRadius_of_nonneg

-- Remark 3.3.7 · p. 53. Matrices of size at least two over ℤ have no unital character into ℂ.
-- Matrix units illustrate the role of the extra unit condition.

-- Definition 3.3.8 · p. 54. A positive common eigenvector for multiplication with eigencharacter FPdim
-- is called regular. Its positive scalar multiple represents the same ray.
#check PositiveBasis.IsRegularElement

-- Proposition 3.3.9 · p. 54. A permutation of the basis extending to an
-- anti-automorphism preserves Frobenius–Perron dimension.
#check PositiveBasis.fpDim_anti

-- Corollary 3.3.10 · p. 54. A basis element of dimension one is invertible,
-- with its dual as a two-sided inverse.
#check BasedRingData.basis_mul_dual_eq_one_of_fpDim_eq_one

-- Proposition 3.3.11 · p. 54. The basis dimensions are the coordinates of the
-- canonical two-sided regular element of a fusion ring.
#check BasedRingData.fpDim_isRegularElement

-- Definition 3.3.12 · p. 55. The canonical regular element has coefficient one at the unit. Its FP
-- dimension is the sum of the squares of all basis dimensions.
#check PositiveBasis.globalFPDim

-- Proposition 3.3.13 · p. 55. Positive unital homomorphisms preserve dimensions.
-- If all target basis elements occur, they carry regular elements to regular elements.
-- For fusion rings the factor on canonical elements is the algebraic integer
-- FPdim(A₁)/FPdim(A₂).
#check PositiveBasis.fpDim_map
#check PositiveBasis.map_regular
#check PositiveBasis.map_canonical_regular

-- Lemma 3.3.14 · p. 56. A nonzero algebraic integer all of whose conjugates lie in the closed unit
-- disk has a positive power equal to one. Use the number field generated by the integer.
#check NumberField.Embeddings.pow_eq_one_of_norm_le_one

-- Proposition 3.3.15 · p. 56. An integer matrix with spectral radius equal to
-- its largest singular value and strictly below two has radius 2 cos(π/n), n ≥ 2.
#check kronecker_max_root
#check matrixRadius_eq_two_cos

-- Corollary 3.3.16 · p. 56. A simple dimension below two in a fusion ring is
-- 2 cos(π/n) for an integer n ≥ 3.
#check BasedRingData.fpDim_eq_two_cos_of_lt_two

/-! ### §3.4. ℤ₊ -modules -/

-- Definition 3.4.1 · p. 56. A module with a distinguished ℤ-basis is positive when basis actions
-- have nonnegative integral coefficients.
#check PositiveModuleBasis

-- A positive submodule is spanned by a stable subset of the basis. The basis of a direct
-- sum is the disjoint union. Indecomposability excludes a partition into two nonempty
-- stable subsets.
#check PositiveModuleBasis.IsStable
#check PositiveModuleBasis.IsIndecomposable

-- The errata supply the missing definition of a based module. In its distinguished
-- basis, the action of the dual of each ring element is the transpose of its action.
#check PositiveModuleBasis.IsBased

-- The distinction is substantive even at finite rank. In the correction on p. 56,
-- b² = 1 + 2b and b* = b, but bv = v + w and bw = 2v + w give a nonsymmetric matrix.

-- Definition 3.4.2 · p. 56. A nonzero proper subset of the module basis cannot span a submodule in
-- an irreducible positive module.
#check PositiveModuleBasis.IsIrreducible

-- Exercise 3.4.3 · p. 57. (i) For a based positive module, stability passes to complements and
-- irreducibility is equivalent to indecomposability. (ii) Give an indecomposable reducible
-- positive module without these hypotheses.
#check PositiveModuleBasis.IsBased.stable_compl
#check PositiveModuleBasis.irreducible_iff_indecomposable

-- The counterexample in the erratum uses the representation ring of sl₂. Its j-dimensional
-- simple acts by jv on v and by jw + ((j³ − j)/6)v on w. The line through v is stable but
-- its coordinate complement is not.

-- Additional lemma in the correction to 3.4.3(i). For a finite-rank based ring, every
-- indecomposable positive module is irreducible of finite rank. No transpose assumption or
-- finite module basis is needed. Average the commutator with a stable coordinate projection
-- using the identity from 3.1.8. Each term is nonnegative and the sum vanishes.
#check BasedRingData.average_mul_swap
#check PositiveModuleBasis.stable_compl_of_finite_rank
#check PositiveModuleBasis.irreducible_and_finite_of_indecomposable

-- Proposition 3.4.4 · p. 57. Every nonzero irreducible positive module over a
-- fusion ring has a positive common eigenvector with character FPdim. Every positive
-- common eigenvector is a positive scalar multiple of it.
#check PositiveModuleBasis.finite_of_irreducible
#check PositiveModuleBasis.exists_unique_positive_regular

-- Definition 3.4.5 · p. 57. The coefficients of that regular vector define the dimensions of module
-- basis elements up to simultaneous positive rescaling.
#check PositiveModuleBasis.RegularElement
#check PositiveModuleBasis.RegularElement.dim
#check PositiveModuleBasis.RegularElement.rescale

-- Proposition 3.4.6 · p. 57. A single finite set of action tables covers all
-- irreducible positive modules of a finite-rank based ring. Two realizations of the
-- same table are isomorphic through a basis-preserving linear equivalence.
#check PositiveModuleBasis.exists_bounded_action_table
#check PositiveModuleBasis.finite_action_tables
#check PositiveModuleBasis.based_equiv_of_same_table

-- Exercise 3.4.7 · p. 57. Classify irreducible positive modules over ℤ[G] by conjugacy classes of
-- subgroups. Do the same classification for the representation ring of S₃ separately in
-- characteristics 2, 3 and all others.

/-! ### §3.5. Graded based rings -/

-- Definition 3.5.1 · p. 58. A degree map on the basis grades the ring when each constituent of ij
-- has degree deg(i)deg(j). Faithfulness means the degree map is surjective.
#check PositiveBasis.Grading
#check PositiveBasis.Grading.IsFaithful

-- Theorem 3.5.2 · p. 58. All components of a faithful group grading have the same
-- dimension. For a finite grading group, multiplying the neutral dimension by its order
-- gives the total dimension of the fusion ring.
#check BasedRingData.componentFPDim_eq_neutral
#check BasedRingData.globalFPDim_eq_card_mul_neutral

-- Proposition 3.5.3 · p. 58. A fusion subring of half the total dimension is
-- precisely the neutral component of a faithful grading by the group of order two.
#check BasedRingData.grading_of_index_two

-- Remark 3.5.4 · p. 59. In the group ring this specializes to normality of an index-two subgroup.
#check Subgroup.normal_of_index_eq_two

-- Definition 3.5.5 · p. 59. Integral rings have integral dimensions on all elements. Weakly
-- integral rings have integral total dimension.
#check PositiveBasis.IsIntegral
#check PositiveBasis.IsWeaklyIntegral
#check PositiveBasis.IsIntegral.isWeaklyIntegral

-- Lemma 3.5.6 · p. 59. If the dimensions of two positive elements add to an integer,
-- then the dimension of each summand is an integer.
#check PositiveBasis.integer_dimensions_of_sum

-- Proposition 3.5.7 · p. 59. A weakly integral fusion ring has a faithful grading
-- by a finite elementary abelian 2-subgroup of the rational square classes. The
-- components have distinct squarefree labels. Homogeneous dimensions are integral
-- multiples of the corresponding square roots.
#check BasedRingData.exists_dimension_grading
#check BasedRingData.DimensionGrading.finite
#check BasedRingData.DimensionGrading.square
#check BasedRingData.DimensionGrading.radicand_injective
#check BasedRingData.DimensionGrading.dimension_homogeneous

-- Corollary 3.5.8 · p. 59. A fusion ring of odd integer global FP dimension is integral.
#check BasedRingData.isIntegral_of_odd_globalFPDim

/-! ### §3.6. The adjoint based subring and universal grading -/

-- Definition 3.6.1 · p. 60. Generate the adjoint based subring from the constituents of every
-- product of a basis element with its dual.
#check BasedRingData.adjointSupport

-- Proposition 3.6.2 · p. 60. A based submodule for the adjoint action on one
-- side is also stable under the action on the other side.
#check BasedRingData.adjointLeftStable_iff_rightStable

-- Lemma 3.6.3 · p. 60. For two elements of one indecomposable adjoint component,
-- the first times the dual of the second belongs to the adjoint subring.
#check BasedRingData.sameComponent_iff_stable_subsets
#check BasedRingData.mul_dual_supported_in_adjoint

-- Theorem 3.6.4 · p. 60. The indecomposable adjoint bimodule components form a
-- group. Products of homogeneous elements characterize its multiplication, the
-- adjoint subring is neutral, and duality induces inversion.
#check BasedRingData.adjointComponentGroup
#check BasedRingData.component_mul_iff_homogeneous
#check BasedRingData.componentDegree_eq_one_iff
#check BasedRingData.componentDegree_dual
#check BasedRingData.universalDegree_eq_iff_sameComponent

-- Definition 3.6.5 · p. 61. The universal grading group can be presented using one generator per
-- basis vector and a degree relation for every nonzero multiplication coefficient.
#check PositiveBasis.UniversalGradingGroup
#check PositiveBasis.universalGrading

-- Corollary 3.6.6 · p. 61. The universal degree map of a unital based ring is surjective. Every
-- faithful grading factors through it by a unique surjective group homomorphism.
#check BasedRingData.universalGrading_faithful
#check PositiveBasis.Grading.lift_unique
#check PositiveBasis.Grading.lift_surjective

-- Definition 3.6.7 · p. 61. Iteration of the adjoint construction gives the descending upper
-- central series.
#check BasedRingData.upperCentralSeries

-- Definition 3.6.8 · p. 61. Nilpotency means that this series reaches the span of the identity. The
-- first such index is the class.
#check BasedRingData.IsNilpotent

-- Definition 3.6.9 · p. 61. For a commutative based ring, the commutator of a based subring B is
-- generated by basis vectors x with xx* in B.
#check BasedRingData.commutatorSupport

-- Example 3.6.10 · p. 61. In the representation ring of a finite group G, the based subring of G/N
-- has commutator the representation ring of G/[G,N].

-- Exercise 3.6.11 · p. 61. For a based subring B of a commutative based ring, show (Bᶜᵒ)ₐ𝒹 ⊆ B ⊆
-- (Bₐ𝒹)ᶜᵒ.

/-! ### §3.7. Complexified ℤ₊ -rings and ∗-algebras -/

-- Definition 3.7.1 · p. 62. Complex conjugate linearity, involutivity and reversal of
-- multiplication define the star operation. A positive trace is tracial, preserves star and is
-- strictly positive on xx* for nonzero x.
#check StarRing
#check StarModule
#check IsPositiveTrace

-- Example 3.7.2 · p. 62. On complex n × n matrices the star is conjugate transpose and each
-- positive multiple of the matrix trace is positive.
#check Matrix.conjTranspose
#check Matrix.trace

-- Proposition 3.7.3 · p. 62. A finite-dimensional complex algebra with positive trace
-- is star-isomorphic to a product of matrix blocks with positive multiples of their ordinary traces.
#check IsPositiveTrace.isSemisimpleRing
#check IsPositiveTrace.exists_starAlgEquiv_matrix_blocks

-- Corollary 3.7.4 · p. 62. Every nonzero idempotent has strictly positive real trace.
#check IsPositiveTrace.positive_of_idempotent

-- Remark 3.7.5 · p. 62. The idempotents in 3.7.4 need not be self-adjoint.

-- Lemma 3.7.6 · p. 62. If every positive power of an element has trace zero, it is nilpotent.
#check IsPositiveTrace.isNilpotent_of_trace_powers

-- Corollary 3.7.7 · p. 62. The complexification of every multifusion ring is semisimple.
#check BasedRingData.complexTrace_positive
#check BasedRingData.complexification_isSemisimpleRing

/-! ### §3.8. Weak based rings -/

-- In the weak version of 3.1.3, the value of τ on a paired product may be a positive integer
-- depending on its index. Class sums of a finite group then have weights equal to their class sizes.
-- Finite rank gives a weak multifusion ring, and a basis containing 1 gives a weak fusion
-- ring in finite rank. In the double-coset convolution algebra for H ≤ G the characteristic
-- functions of the double cosets S have weights |S|/|H|. The finite-rank version also
-- admits Frobenius–Perron dimensions.
#check WeakBasedRingData
#check BasedRingData.toWeak

-- Exercise 3.8.1 · p. 63. Determine the analogues of the chapter’s results for weak based rings,
-- with positive weights in the duality pairing.

/-! ### §3.9. Bibliographical notes -/

-- The notes trace the terminology, universal grading and dimension results to the literature.

end Chapter03

end books.Etingof_Tensor_Categories
